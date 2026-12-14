(* RELOCATED Src_zlib_checksum_fuzzer_dsl -> Src_zlib_checksum_fuzzer_dsl (cross-target law dp7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]













































 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrP.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac ITree Nodes Decode SysStep MonadX.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg F_syscalls StdioFiles Stdio_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_F_stdio_write () := KReplay.lz_vm "#$BsI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00!sH<4list00C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees3Lib4Step8rw_cellsC:!slU4D17b2DP5DPImg5psegsC56Stdlib6ZArith6BinInt1Z3addC!w>@;bv_unsigned!wE>Z03!vxG1C<!uH]=F_stdio_write:StdioWrite4Body5frame!vP_!sx%Files:file!wJ&!x8V4Spec6Prelim7zlengthI!v[?0!u-`F_syscalls7got_sspK!z]A2I!z]Z5Cells4cell00K!skf1!z<A7Z_to_bv!v=j9ssp_guard!v?B1!}v[3Mem7mem_inv!sj[5Frame5munch!#3n<prod!#5h-!sF81!~X=sub!~-@2!u5bwmono!sja3stk!y6AD!#4L,_in_range!vR25Logic3and00!v,<2le!v+@!vg=2lt!trA:bv_modulus!v,[8StepFast;sf_evt_ste!~B>uni!{%^!wB&mkRK!#;MB!y:\8PropExec7seg_romK!#>;C!#30AD!#30%_obligation_1K4ELinuxProcessSemantics5Riscv5Instr5instr06!sRHmsize04!wA=bool!wA]6MState2MS!t\A7Prelude4tree02!sSO1!xCD!sH3!|N%2eq01I!s@;0C!tQ:?!s<2>!ta$!sE+:fetch_wordI!vrA0!w:B2!tPZ8is_ecallI!yBM!ud<!w7&DecodeC:d!s-$_any!~Wd?sf_install_loa!#C;A6bv_addC!y-Isext!v|<3nat!#G\-!sE71!#5WDextract!#6b=N01!x1K6BvBase@le_bytes_to!yY$K!xqY>machine_result01!xyA3Sem4core00K!sOJ1!wPI9bvmap_setI!u@Y=!u@'state!#KL\!z50load8_direct!#Cyf2!skg5!uQd=sf_addr_ztobv!#=u;6of_natC!#5P68eq_trans!#;Mc9b_addsext!#PG_D!#AB'!#;T&add!vHd6!vH$2!snd7sf_refl!vj<ind_r!vjd5!ul`!vf$F!vf7_rC!~MD5alu64!#?1Galuop!#>i\!#Ax+alu_add!#@zM:!x9d8sf_congT!tDN7!#=8Y<write_to_mem!u0[3Mem2wa!se_3le8!vWd@!#=^,store!#;:Q=!zO$!#;?&!t]h!tU$!#8/&I!#>#?!#]m`>!#]m&_boun!}X\!#8U$:!sp%size!#RB<pow!#6N`!#Tx%!vB%_c!w;$!#GE74True!~+]!t<$A!v>+!t=%ok!vAa5c!v<$!sj`7cell_at!sla6c!zm`!yT2!~n$!t_a8!uM$up!zC\3TacA!wm%lb_of!{9&!#Mr;!#a:$!t<fu!t<-!st^5dfact!sh_?!{z&tx_introK!sr^4ibnd!#Q/93and!#Q09!}'%0!#?677f_equa!#?S86eq_sym!#3?;9add_assoc!w&`ib!}z^3Tac9!w&+!sl_@!|H+frame_h!#Tu8or00C4!v0&9micromega;ZifyClasses7rew_iff!sMB5mkre!#Cm9if!#D3&!si@6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!sKB9and_morph!u1Ceq!vB$!ys24Znat5Nat2Z9is_nonneg!z@<>pow_po!sND:pow!sJ&I!te5:ZM!tp,!s_$!yQ$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'!z17!su%5eKin!#[]=uni!t\?4ki!#3Z$!t|D6!sJF4K!uHL!tA77EnvRing5PExpr03!sIE2!sIE1!tbD3Op203!w$<8B!u&&C!yQ@CZ!sT$Checker_s!#;0$!sX?=!sX0C!ye<4fi!#:e]Mem:!#<F$_le8K!t`@!{e02!vWD5Psatz!y08!sO82!tLN1!}3@3!sD@!yrF4!{4F3!#9E^6wds_okI!#;`^wdesc!#y8\!sj-1!uA_>munch!#E#$_w!#KX\Frame;wmono!#Et`3Tac;stk!ta&h!#SeM!#QR\!#VH&8!#VH%i!#9d;7add_0!#ZB]!#\A04!snj!#rFN5!sRG;branch_cond02!#IL;4negb!#fYH6bv_eqb!ugd!#Yo&1!spd<sf_!u]&pc!#C275proj2!#Sd<eqb!#8%'4Bool!s'$>negb_false!#A=6!#e/+eqb_eq!#:bH1!#I=;!#97]4Exec3ev!#eJ`@!#aY&lit_self!}>d6v!}<%!#pc?9bv_!#c&$!#riEn!sKFnot!#cfD2w!#zzb6ret_pc!slb;!sl%_fold!t_cw1_lit!#3IM4!#8vastk_release!zy`8evt_don!$-o82ex!#{{3!s@,1C;!tHU!$<7C@!s=-_post".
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

(* unused in this slice, removed at assembly: STDIO_WRITE *)Definition STDIO_WRITE_DEPTH : Z := 112.   (* its frame; __syscall_ret only builds a frame on the error path, never taken *)

(** the gather list of the FIRST writev, as Spec/Stdio.stdio_write builds it *)
(* unused in this slice, removed at assembly: iovs_of *)
(* ================================================================= *)
(** ** pure facts about the model's iovec bookkeeping *)
(* ================================================================= *)
(* unused in this slice, removed at assembly: zlength_to_bytes *)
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

    (** the frame at q = sp - 112 with the iovec words w1..w4 and the canary *)
    Definition frame (j0 : list byte) (w1 w2 w3 w4 : word) : list cell :=
      [CB 8 j0; C8 w1; C8 w2; C8 w3; C8 w4; C8 canary; C8 s6i; C8 s5i; C8 s4i; C8 s3i; C8 s2i; C8 s1i; C8 s0i; C8 ra].

    (** a data range the writevs read: known bytes of the INITIAL memory, either empty
        or clear of everything this function writes (the stack below sp, FILE+32..+64) *)
    Definition data_ok (p : Z) (l : list Z) : Prop :=
      bytes_at psegs m p (to_bytes l)
      /\ p + zlength l <= 2^47
      /\ (l = [] \/ ((p + zlength l <= lo \/ bv_unsigned sp <= p) /\ (p + zlength l <= Fp + 32 \/ Fp + 64 <= p))).

    Lemma data_ok_task : forall p l, data_ok p l -> p + Z.of_nat (length (to_bytes l)) <= 0x800000000000.
    Proof. intros p l (_ & H & _). rewrite length_to_bytes. unfold zlength in H. exact H. Qed.

    (** the iovec list [iov] the NEXT writev will carry, as the frame words describe it:
        [iovcnt] = its length, [iovp] = the register s3 (q+8 for two entries, q+24 for one) *)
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

    (** the same through the 64-bit word the code computes ([p + k] may reach 2^64
        exactly when nothing is left: the word wraps to 0 and the list is empty) *)
    Lemma data_ok_skipn_w : forall p l k, data_ok p l -> 0 <= k <= zlength l ->
      data_ok (bv_unsigned (Z_to_bv 64 (p + k))) (skipn (Z.to_nat k) l).
    Proof.
      intros p l k D Hk. pose proof (bytes_at_bound _ _ _ _ (proj1 D)) as BB. rewrite length_to_bytes in BB.
      change (Z.of_nat (length l)) with (zlength l) in BB. pose proof (proj1 (proj2 D)) as T47.
      rewrite unsigned_lit by lia. apply data_ok_skipn; assumption.
    Qed.

    (** the iovec bytes inside the frame *)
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

    (** the common exit        : cnt == rem.  FILE pointers reset, canary check, epilogue. *)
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
              F (Z_to_bv 64 (addr! (AddrP.f___stdio_write + 0x94))) fc None m1 (seg_rom psegs)).
    Proof.
      ltac2:(KReplay.run1z (kr_t_F_stdio_write ()) [] "#-&rp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q10Q11Q15!s\%<O1pB1!t=$=g002]S1>Q1<O1S1?Q1:!s%hg003=S1@g004CS1AfIg005KS1Bg005hS1CQ19p,2spO2S1Dg006RS1E!ua270S1FQ1FQ!ug'GO1S1H!s2%IO1S1JO1S1KO2S1Lg007UfHfGfFfEfDO5O4Q1@Q1AfJp,2Fpg0095p,5flagsp,4wendQ1Bp,!tb$:GS1Mg00;OS1Np,3bufO2O2S1Op,1Bp,3wfn!s0%7bufsizep,2fdp,4modep,3lbfp,4tailO;!tH+Kg00;mg00=<S1Pg00=\S1Qg00>aS1Rg00?fS1SQ19g00@LS1TO2S1UO1g00A]S1VQ1QO1O3!sv+LQ1TQ1PQ1QQ1Rp,6canaryO1Q!sQ+S1WO4g00B=S1XQ1AfMO2g00CAS1YQ!tQ$DES1ZQ1NQ1NO2S1[g00DeS1\!s9%g00EES1]Q!w[$EbS1^Q!w+%_O2Q1DO4!tN$[Q!sW'!va$2FpQ1^Q!z@%`O2S1a!s>0!zS$bO2S1cO4!t{$[!uN$3S1dp,1mfNO3g00F@S1eQ1A!s9$O!s9$GDS1fQ1AfPp,2loQ1L!uU$HF!yV,g00I9S1gg00ITS1hg00J0S1iQ1D!sC$JNS1j!uF%JjQ19O1O2!s?$KSS1k!t=$4POSTg00L`S1lp,2stO2S1mg00M@S1nfLQ!wl$Q1LO2S1op,2gpp,2tpfKfJfI!sD'MQ1Np,1sO2S1!{?$q!s@%!v#$O2S1r!z^,fCfBfAf@f?f>!sf'^!{f-F!s/-F!s;4!s>/!|,,sO1S1t!s2%uO1!s$1S1v!s51wO2S1xf=p,2s7p,2s8p,2s9p,3s10!s+$1f<f;f:f9OOp,1F!tu=F!t`-F!s51!sD+!tr&yO1S1zO1S1{O1S1|!s<%}O1S1~!s2$20!s,%!tt%22!u%+2S23p,2fcg00NBS24Q1:O1S25fRg00NdS26Q1A!|K$OmS27Q11!zP%28!u&$F!v^1!u9>!wE2!sS2yO1S29O1S2:!tq%;O1S2<!vw+2=O!wA32>!s95?g00PPS2@Q28Q2?O2O3S2Ag00QCS2Bg00QoS2Cg00R[S2DQ!uF&!tK$E!uF$zO1S2FQ2@Q!s7%!t3$!sl$GQ27!s;&1FQ14O1S2HO1S2I!sT-=!sT%!t#'2Q!yU$2JO1S2K!sH$!uN$L!sY$KQ2L!t&%MO5S2N!t%$!s~$Og00S;S2Pg00T=S2QQ1:Q!s+@g00Tj!x&&Rg00UWS2SQ1:f9O2Q2RO4Q!s5%CO2S2T!s8/IO2S2U!sr'R!s<%!z}$!s`&S2VO4S2W!s@+gpO2S2X!tS1!s_&f?!s\+Y!s8&GO2S2Z!t/43s11!sR+[O4!t_+LO2S2\!u_7!t2'A!s^+]!s8%Q1rO2S2^!u<6!uv'S2_!t0+KO2S2`!t&8Q1x!sW+a!sU&EO2S2b!tS3;!sN+cO4O4S2dO4Q25!wm=!s_'B!s_+e!tB'qO2S2f!u468!sR+g!u4'p,2t!wG$h!t,9>!sY+i!s8&FO2S2j!sN3<!sN+k!wC,Q1oO2S2l!u6?@!s_+m!s['!#76$1BO2S2nO2S2o!uB43s10!s_+p!wQ+JO2S2q!t79=!sV+r!s8&DO2S2s!sN3:!sN+tO4!wR%uO4S2v!#6^7FQ!#5U0wp,2fcQ25fRQ!#5C%O7S2xg00V9S2yQ!#Cr$28O1S2!~}${Q2SQ2zQ2AO2S2|O2g00VSS2}Q2{g00VmS2~Q1AQ23O2Q2|O3dQ2yg00WoS30g00XOS31O2S32Q2}Q!s9%oS33Q2AO1Q31!sW%!tF$Zg00YoS34!#??$35O1S36Q2SQ35Q1\Q!s?$Q2NQ2OO4O2S3!}k$}Q36g00Z[S38!s{&7O3dg00[LS39!tj$!u`%fRg00\]S3:!vC$rg00]BS3;Q2KQ19Q2MO3S3<O3S3=g00]mS3>Q!s%7g00^LS3?!#7-%3@!#7;,3AQ1?g00^k!#Br$_T!s-%`2f0O1O4i202bspB0120S3BQ2n!#4~$a2S3C!uy%b:S3DQ1=O2S3E!un$DQ1=g00bcS3Fg00cLS3GQ2E!y-$Gf0!}<=!s+%tQ2s!#5[%qQ2VO4S3HQ!#5%+!{?&fHO2S3IQ!#4M/MO2S3J!su1eQ2^Q!#3g$!#4g'aQ2jQ!|j%S3KO4S3L!~}C!#7>$S3MQ2fQ!~P%!~C+YQ2ZQ2r!su%NQ!}Y3]Q2UQ!|f%!#5/'iQ2bQ2cO4S3O!|#%O5!{y$!x\%23!|&&2OO2S3PO3!{p'O5fSO4O2i211x!w_$1Q3Cg00d<S3QQ2xO2S3Rg00eCS3SQ1AfR!#Em%PQ1Qg00fTS3T!#J5&O1!#H+%3T!}C'iO2S3UO1S3V!#HH'Q!s7%W!sS'W!s@,!#AY>!#?C'~!#>L2!~?%O1S3X!sq2!#Ko%!sC%Y!t64O!s?%Z!tX62nO1S3[!tr;!#LA$O2!ui+!u36F!u94!uK/|!u:5S3\!uE/!tJ'[!tJ4!#M[&O2S3]O1S3^!tv3!s/,T!#Gk'fd!s|/V!sP5!#NM%!x56^!wH-!s%qG!u}5!s$N2!tz4!#PZ$!u_6g00gYS3_Q!#5/9!s%~!s%~!s%/A!vOF!s$0S3`!s95a!s95b!s95c!s95d!s95e!s95!#U='2!#S|+!s$CS3gO3S3h!s:1i!v$=f!tF5jQ2nQ3=f7!#<_&QO1Q2S!|o%O2S3kO2S3lg00h^S3mQ3=!#T1'2LO2S3n!s6'g00imS3oQ3jO1S3!#SI$jMS3qQ1:!s^$!|B%BQ1C!#<Z$O2S3r!#Iy$2!sD&3n!s]%kS3sQ1rQ2KQ2MO3g00l6S3t!tG,O6g00mHS3u!s:'Q3j!u:$N!sF%4O5O:g00nPS3vQ3RO1O;Q1kQ1AQ1mQ!#AQ%!#A26Q27Q!#OB>!s;+!#OBH2JO1S3wO1S3xO1S3yO1S3z!wG,{!wZ5!#5Y3S3}Q!#O8$3}O2O3S3~Q2BQ2CQ!#O%$!#N:%9O1S40!#NK+!so$2O3S4!uK%EQ!#Ni-!tH$!#Ni%!#NY$!tj$42!#NY%42!sb%3O5S44Q2OQ2P!#=M6W!#>u,!#L`%Q3]O2S45!#>v'\Q!#J;'uO4!#UL:!#Er$1O1S46O1S47!ux+2S48!#E|749Q2yQ!#Eg'3~O2S4:!#D1$2{Q!#E]%wO2Q4:O3dQ!#EH&Q33Q3~!#EC-!#E'4!uk$O4O2S4;!#E'&Q38!s^%4;!su$!#Dy0!#?>%1rQ!#Do'43O3S4<O3S4=Q3AQ3BQ3]!vA$CQ!#CP,Q3FQ!#CF'41!#CF'!#Ai-!#A'8o!#A''!#@r$S4>!#@u2wQ!#@j6!#@e'Q3QQ49O2S4?Q!#@[/!#3Q>j!zb44@Q3]Q4!#3Q8^!~B$3mQ4!#3F+42O2S4A!s6+3oQ4@O1S4BO2Q!#3<$4!#3<,3r!zQ%!#31&4AO2Q!#3+'43O3Q!#3#&!sN$6Q!~z'42Q4@!~z&!sA$!~z$Q3vQ4?O1O;g00oYS4CQ1:g0107Q2n!{$&D!w+$}Q1:f0!tX+!#f/0O!u<$EO3i221b!vs$2S4FQ!su$!sZ0!#5N%!t$%G!s^%HQ!sQ+4EQ4F!tt$:Q4EO2Q4Hg011>!#gB-1B!uO$!#6H12nO2S4IQ!s{'J!v#$1B!s7%6!u7%Q4JQ4EO3e!s5'D!s5%g012RS4Kg013:S4L!us&3S4Mg013f!v''!sn,MQ4EQ1:eO3!#6N,!~v4!#Jm1!~k,3JQ3K!~k%4>!~k&!~<-S!#7-AF!#6w<!#7I-!#3R$:!z\,N!zo5O!s95P!#6f%4P!#5S$Qg014oQ4L!#6?%!#6]-!sf$!#6?&EQ!#^s-!t<$!sA,!s\+40O2O3O4S4R!#6O;!#NF6!y#$S4S!vb:S4T!#U@9!#6B0U!w+5O7!#6?/4QO2S4V!#6?148O2Q4V!#6?24Q!#6?AR!#6?'W!#6?-!s^$4WO3dg015[S4X!|9$!#5j$Q!#9]9!s+/cQ2b!#Qs%`!#Qs$4Y!vS-!#^R%f0O2S4Z!#Qs0NO2S4[!w71M!#Qs'!#R5+a!#P|,4\!#]oD!#SS&!#Qm3mQ3IQ2i!tQ%!#7e1e!#7e+!#S<'Y!#S<+O4S4]!|0'!x&,T!x&,O2i231tpB0123!}P%f0O5!}N,!y/&!xh7!#@v<!|_5!|}8}!|C'^!|V3!s$3S4_!|f'_!|f%`g016eS4aQ2C!#@&5!sy$!|N61^!#P/$!#@E,`!#@=%1`!t$%bO4S4c!|l&!{~:!|%%6O1S4!#Hl+2S4e!vD'g017QS4ffSg018US4g!#:D-3`O1S4hO2S4iO1S4jg019TS4kQ4EO1S4lO3S4m!#@4-n!|s1`O2S4o!|s3UO2Q4o!|s4`!|sBc!|s+p!|s0`O1Q4p!|s%:TS4q!#@9-S!#@96bO3O3S4rQ3Ag01;fS4sQ3A!#9[%4EO2O2Q4mQ1=!#@K5!{|5!}I2!#4k+4[Q!|`'!{E+!t\%4U!#@820!#@84nO2S4tg01<cS4uQ1AfS!#@=+`Q3YQ4rQ4Ef8!#?m5YO2S4vO2S4wQ2yg01>5S4xQ3AO2S4yQ3mQ4rQ1aQ4i!#?g&r!#?g/!y{$!#?g&1a!#?g/b!#?g,!sN$!#?g+1`Q3`!#?g%1!xk$zO4O5O<Q3vQ4t!#?j$1>TS4{!uF0f8O5Q1gQ1hQ1i!#x=&4|!s6$!zM+g01?`S4}Q3i!{-%g01@iS4~!{W'!#uy$50Q1bO2S5!#zF%1AFS52Q1AfTQ4jQ1R!z{%53f6g01BXS54g01C4S55!sK$!w&1g01DCS56Q53O1f9Q4wQ2}!w4'g01EGS57!sT%O2Q4vO3eS5!wX$4xQ56Q3Y!}$$59O:O7Q1X!{g$f!tY$g01FMS5:!t%$S5;O3!t}$GRS5<Q1AfU!x\253f:Q58Q59Q54O;!$$b$Q4ffUQ4jQ5;!yf$Fpg01H^S5=!s_&53O3O4g01IeS5>!~9,>!s%~!s%~!s%~!s%~!s%M4@!#9J35?!s95!sL4!s$~!s$~!s$MS5AO1S5BQ4h!~i%K3S5CQ1<Q5;O2S5DO1S5Ef2Q2yQ30Q2DO2S5FO6!#3Y$Q4iO2S5Gg01KSS5H!{m%!st%5Ef3Q!sQ+BQ4iQ5EO2S5IQ5!}q$J!#Mh&i!}V$LaS5K!~c$NQ4iQ1aO3S5L!#6y%!$1O-!#i;@!#?Y02JO1S5M!uxAN!#VD5!$,l0O4O2S5OQ1;Q1[O1S5Pg01McS5Q!uM%!#3#&NoS5!#vR$!#7N%5S!s4'!t0+zO1S5TO1S5UO1S5VO2S5WQ24Q1NO1!s-0!t8$XO5S5Yf3f2g01P2S5ZQ5LQ1g!vH&5I!#7p'!sq%[O3S5\Q1gg01PMS5]Q1gQ5]Q5]O2S5^O2S5_O2f1Q5ZQ5\Q5_Q3q!$5F$!w<$^Q15O1S5`O2Q1BQ1aQ5!u>$!$5O,BQ1`!s<$O2S5bg01PiS5c!wd'NQ1Bf0!sF$!#E+$S5d!x>%f1O6g01QFS5e!u1$bQ5ag01QbS5f!#;-'5`O3O4O6!tn$]Q5^Q54!s2']!s2$4O4S5gO4S5hO4O4g01RES5!#:}$!wU$IQ5YO4eO7g01SGS5j!wk-!sA$g01TMS5kQ1Af[!sC$;!sC'Q1wQ1Wf0f>Q4CQ4xQ3AQ4xg01UZS5l!{1&1wQ3oQ3!|H$mO2S5n!{o&o!{R,3of0!#:A$pQ1wO2O2i241n!v2$4g01V4S5qQ5J!sy'a!|+$!|%&rg01V[S5s!vq'hQ1Nf0!#@V%!s4$Q1Ng01W@Q1hf1f0O2O1i251y!sJ$5!sP%S5t!y7%!x',!sl-`O1S5uO2S5v!s>/5EO1S5w!}J$W^S5x!xH-!xQ,!sp0!s19B!sS&!~D$g01XD!u,+XgQ1B!u,&4O2i261m!s]$6!v>%S5y!w]$vQ!tM_5y!uk$!up%!tT$!s1$O2S5zQ4hQ5ug01YKS5{Q4!t5-3oQ3o!s|:4x!#4c%!xM'!w/'|Q3`Q1`Q4zO<OBS5}Q5EQ5w!sT&5w!#H$$1N!s=%O3eOBQ51Q51!sH'1!sH,1Q51O3eS5~O<S60f3O4Q5rQ5qQ5G!#6v%1aO2S61Q!y8=5t!sN$i!#Dd&iO2S62!vt'}O<S63f5O4Q61Q5qQ1gQ!#DF05BO2S64!zO%65O2S66!sL5!#732H!#6V,67!{6&O2S68g01Z0Q4|Q65!sj3!u-,67O1S69O2S6:!sa$g01ZYQ4|Q4|Q2yp-0Q4|!vG$!s1%Q4|O3eO3!u~A64Q6:!y`m5zQ5BQ69Q!yNN5|Q5AQ6!#c`$NQ67O2O<!xq+5~O<O6S6;f9O4S6<Q!vM$[?S6=Q5DO1S6>!xf&5EO2S6?g01[dS6@Q50!#T-+29!w?'AO2S6BQ1j!sY$0O2S6C!sg&6AO2!s?&4~Q50!s7$S6DO2!$MS$!$MY%6E!t?'!sd$FQ5]g01\LS6G!s[%f1O3pB0000i272Ha!u^$7S6HQ!sS$!t<'!s~/!sF$IQ!u+&bO2S6JQ!tg+1b!tg+51!t\3K!s|&!tL%1b!tL,!tF'L!tF0!sh0!sF$M!wk$Vg01]0S6NO1Q1>Q6NO1g01]\S6OQ1Nf!{Q$Pg01^:S6QQ1!sE%^XS6Rg01_<S6S!s;'_gS6Tg01`FS6UQ6Ug01`fS6Vg01aFS6WQ!sQ&Q6TQ!sG$Q!sB%jS6X!sB:bNS6Y!#5v$c9S6Z!s1&\S6[!u3$3O2S6\g01d?S6]!y]'S6^O3S6_g01dbS6`Q!sA%1wO2S6aO4Q1lO7Q!tC9Q!t>$Q!t9$Q6a!sa&5`O2S6bO3S6cQ6`Q6\!sl&O7S6dQ24Q6UO1Q!uZ9!t8B!sw%!t>%\!ty'!t>$eO3S6f!t~OfQ!ts%g!sz$!ua'O7O8g01eI!sg,VO2S6hg01ekf0f2Q5F!#Xl$g01f]f0f2O2Q2D!#X7$gI!ta$if1O3O4S6ii284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!zV$;!vm$!#>t%f0!wv&j!wc$!s;%Q1w!w6&kf0!#6$$l!sX&6kQ1Bf1!v=&m!sX+6m!sX&n!#?>%!{O-;f0!#4W%5FSEP!sv$oi2<7__arith!tr$<i2=7__sat48!s7$=i2>!s7&9!s7$>i2?!s7%50!s7$?i2@!s7&1!s7$@i2A4cstr!s4$Ai2B3HB!sR%Bi2C4dHa!s4%Ci2D4dHl!s4%DQ5lQ!#A\-5mO2S6!#AX&eQ!#KA$4lO2S6qg01ghS6r!#VW$6sO6Q!#Ba14}Q1WO1O!}o$tQ4i!vD%5I!sw'!#T}-[!#T}&!#Cj$O4Q!#D0$\!#D015N!$26,x!$W+/6uf1f@!#DH-!t`,5N!uD&v!#D;$6w!tY$pQ5N!wl%0124Q!#Cz$5rQ60f4!#=n-61Q63f6!#=#'66Q68Q6;f:O4S6x!s3$>Q6?Q6BQ6EQ6HQ6IQ6JQ6KQ6LQ!#56&Q!#51-Q6PQ!#4u%Q6R!|_9!}{W_Q!#3m'5NO2S6y!}mOy!}m&z!#3b3{!#3b`!sw%!#3II!#3;$y!#3;,Q6hQ6i!~E%!~9%!~0%!~$36j!ul$!xd-!}D$|!}v'}!sN'|Q!}l'6n!xs+!}a;!{$$~!}V%!}K%!}@%!}5%!}&%!|z%!|s%!|k%!|c,!z+%6!z+'eQ6qQ!|@15N!|@&6!$Y:$2S70!|@/!s_&!|@/\!|@+5NQ6u!|@+]!#MJ2L!$7z&_Q3Af\O2!|P+f[!$<x,fZ!s3/Y!s3/X!s3-!$a8/!s:+3s6i!s725!s734!s733!s732!s731!s730!s712ra!~a/!$5Y37!s;-S72f2fC!~~91LQ3oQ5@!wA%3!#3'$74!#3'%1L!#3'95!#3'47!#3'4;O4S75!#3'Cp-0Q!#Fz+PQ6Ng01hog01i[S76!#?X$jDS77Q1NQ3@O2Q!s<$Q!s7&>Q3?O1O2!s6'?O2O3O3g01jmO2S78!s{%Q78!#4:&!v5%9!#BL,kYS7:!sz$!s+$!#BX$3O2f2g01l7S7;!}k$O4f1Q!s2+S7<!#4yw!#4A$!#B>$!#i`%2S7=Q6^O3S7>!#?@/!#@iF7=!#4~+7?!#4~+R!tjU!tL&!tj%4O2S7@!t&&S7A!t$`!#BU%^!#^n3!s%8FQ!$eK4!s$/S7BO2!ur$!tn,C!upa@Q6`g01lUS7DQ!#DY/_O2S7E!$mQ$!t8$F!#9&Ag01m8!s?7f5O6S7G!y6H!s+$7=Q6eO3Q6bO3!#FD6KO2S7HO3S7I!#9L,!s$%!#9R@i2E4__x!~\%Ei2F4__x3!s4$Fi2G4__p!#D~$G!}v0!#E/'1Q67O2!#E+'6kf!#S{$7!#\K%f2!sG$f3O2S7KQ1hQ7Bf!yh$LQ1hf5Q1]f3!vz$O2S7MQ5lf7!#4c&Bf5Q1`O2Q!#aH%f4!u`&!#:n0!s+512;!s+$E!s+$F!s+$Gf0!#5c+!x:%OQ1aO2p,2lo!#Ud%D!#F;&p,4FPLOp,3GLOp,2LOO8!#;g\!#6h$6!#6h&!#;g5!#7G$4}Q7!$]4$2!#D~/L!#;d3]!#D~+LQ72O4Q5Z!#eC&_O2Q1g!#e}+1a!#iG$7P!s:-cQ1cO3S7QQ5^O2S7RO2S7SQ5]O2!#cx&_Q54Q5h!t&%!sB$!s/$PQ7R!#Zw&a!sT%!sl$!s:'cO2Q5gO4O!#d]$O4g01m\!w#&dQ1Pg01n_S7Tg01ocS7U!#hN7!s--!$uv$7TQ7UQ!#iJ+bO2S7V!sR7VQ7T!#8K&WO3S7XeS7YQ7Xg020gS7ZQ!$ux%_!#?117Wf4f0f@Q5FO<Q1Y!sN&Q4ff_!w6'O3g0222S7[!$vS&`!sA%f@O6Q!$vi'Q4f!s?'!sZ&3<S7\Q1Afa!$vt&!tL1f6f@O:Q1f!xP&a!#xO,!$wK%Q4ffb!xg,=!w8$=f0O2S7]!xG$=f0Q4ffc!tH,!$:D>!$2'8`!$2'%SQ1:fUO2S7^!s8/[O2Q2VO4Q!$lq:Q!$ef&7_!$%n,!sB%!z%$`!tG:!sH$S!sd+a!$_<+!s@$]O2S7!$kN'!$kd&WO2S7c!sl,3J!se&d!$3K$!$kZGT!tC+e!$4s5!sR1P!sR+f!s8&XO2S7g!sN,4[!sG&h!$5N7!su1R!su+i!$5f+!s@$\O2S7j!s\9O!s\+k!s8&VO2S7l!sN-\!sG&m!u~%O4S7n!$5e$!$2G'f1!$5eS!$?d:!s/+{O1S7o!#=8-p!s/'qO!#=^=r!$5z%7rO2O3S7sQ!$5u:!sw$!sJ$t!$?c5!tJ$!sD$u!$5{%5V!$5{%5V!s?%vO4S7w!$5{%!v3&!$>{5!$5s-7x!vR'Q4ff1Q!$5i1aO1S7yO2S7zO1S7{Q4k!$ab$7|O3S7}!$5d,7~Q!$5d-7sO2S80!$5d2eO2Q80!$5d27s!$5d@!uK$O4O2S81!$5d-!s^$8!s^$!$5_01!$5_57vO3S82O3S83Q3AQ!$5]$4IO2S84Q7}!$5XJ!s+/7mQ7l!#3K$7j!#3D17i!#3+3_O2S8!}m17!$k&+!#3F+aQ7gQ!|t%!~GD!#4s'!~=37_!tD&YO2Q7k!}i77a!}Q+!#4/'7fQ7cQ!#3l&!$7o0e!$7oD7~O2S86Q!$7j$1!#;d%!#Q~$!$jY5!$en4!s/+!$iT&53Q!$^K187Q3aQ3ZQ83Q2nf>Q!$8a4ZO2S88O2S89Q!$8Q$83Q5[Q7z!$8Q%83!$8Q/!|Q$!$8Q&5[!$8Q-7v!$8Q,!sN$!$8Q+5VQ3a!#ss&VO2S8:!$8Q+86O1O;Q!$8L$!v$&87f>!$8L$!$8?2Q4}Q8!$IN$!#r?&Q!$7p$2Q7{Q3[f@Q54Q!$7^$2!st'!v#&56Q3[O1S8;f?Q89!$7\,Q57!sM%O2Q88O3eS8<Q!$7W+Z!~d$8=!$7W0!t@$5:!sz&>O3O2Q!$7M$3!tG2!te$8<Q8=!$7M13Q7{Q8>!$7M%Q5=!sZ'[O3O4Q!$7C&5BQ7yQ3o!#c&%8>O2S8?O1S8@f2!$-g+iQ7zO2S8AQ!$/5,7yQ8@!$/507zQ8@O2S8B!#va$8C!wc&7zO2Q!$/0'7zQ5[O3S8DO1Q5OQ5PQ5Q!sc%!t+&RQ5!%+G$NQ1^Q3xO1S8EO2!#CP35XO5S8Ff3f2Q5ZQ8D!#E`+8!#~_+8EO2O3S8GQ!$+U+!s3$!$+U+7z!#J'&Q5[!#^<$8H!$+M-5V!$+M&8IQ!$+H'5d!uC%f1O6Q!$+0$8IQ8HQ!$+'&!s]%!$+'%!#=N$!$'\&7zQ8BQ8FO4eO7Q5j!uw/8F!#]-'9!s>$!wv&8F!$'R'!#f065n!wo&J!wW,!$':'8K!#jz'!#Z/&8!#tW$!uj$8@!$'0&8L!#yq@!vx$!#{065VO1S8MO2S8N!s>/8@O1S8OO2!#zNa!v$$N!#{;o7yQ8M!#{;Q3aQ5VQ8:O<OBS8PQ8@Q8O!{O&!u\$!z?&@Q8O!~P$Q!#{[/S8Rf3O4Q8L!wI$A!|p&5[O2S8S!$%4F62!v$&8PO<S8Tf5O4Q8SQ6<Q68Q6=Q!}y%U!t$&!}I%V!#k'q!#v3u!#7i$WO3S8X!#kDM8X!#kD$8Y!#v33!#ivD!#tI3!tS%Z!#j''8Z!~m&[!#tI5Q6o!#Tl\!}\/5mO2S8\!#s:17|O2S8]Q6r!#C}$8^!#U2'6t!#6S$1h!}F$!#rx49!#8P&!#rx1:!#3V15NQ!#r`;6v!#3V%_!t6$K!#rU38CQ8LQ8Rf4!{7/8SQ8Tf6!zS&xQ68Q8UQ!z@t!#pif!z#J!yq&!#piP!#pD-!yg'8[!#pD5Q!#p3^!wb&\!#p3'8]Q!y>-70!y>/!#ov5:!y>+!#ov0;!#9n2!#ov0m!#ov-l!#o\-k!s3/j!s3/iO1Q!#mq/8`f2!z7873!z7&a!z7&!#ma2!z7+5!z757!z7%!#mQ$!z7@!#bY/!#l?+Q!#k_D!#i~D!#iFD!#gxD!#g0CQ!#fkQ8W!#fk,!#fRS!s+$E!s+$F!s+$!#f:07JQ7KQ7LQ!#eE55V!#eE&!#e;^7OQ5[!#e0~!#e0'!z7&\!#e0'!|d1!#e0-8!%-V$2!#76/!#e04;!#76+LQ8`O4Q7YQ7XQ!#am+=!}$2!#am==!ss'O3Q!#ah+>!s<%!#ah4>!sU/\Q1Af?!#ac'!tB0!#ac2?!#Je,!#ac,@!uB,=Q!#aY0A!t9-!#aYR7j!#aG-fO2S8b!s8/l!#aYBb!#]U&8c!#US3oO2S8d!tG9!sH%d!sd+e!#aY1nO2S8!%Lw'!#aY&hO2S8!#`-,7!#ch$S8h!#aYMe!tC+i!#aYCa!sR+j!s8&iO2S8k!sN,85!sG&l!#aYEc!su+m!#aY1mO2S8n!s\9`!s\+o!s8&gO2S8p!u~-!w{%S8q!#aY'8rp,1FQ!#^,+!#aYXFQ!#`{?8s!#`{%8s!#OW$t!#`{%7tQ!#`E'1^Q1IO1S8u!#`M%8u!sS%vO4S8!#`M&!u#&!%/v8!t^'20O1S8xO1S8yO1S8zO1S8!%3A+2S8|!#`m?cO1S8}O2S8~O1S90Q7|O3S91!#`e,92!#`e/8tO2S93!#`e17xO2Q93!#`e28t!#`e@8!#`e'94!#`e-!s^$94!#`eH8vO3S95O3S96Q3AQ84Q91!#`ZV8qQ8p!~L%8n!~E28m!~,4pO2S97!sh1i!}m+!~G,aQ8kQ!{u%!}HD!#3t'!}>38c!tD&jO2Q8o!|j78!$ym+!#30'8jQ8gQ!~m'!#`Z/7x!#`ZD92O2S98!#`Zp!s8&[Q3gO!$1k099Q3cQ3[Q96!#`e$3l!#`J%96!#YA+uO2S9:Q8~!#`W%96!#`W/!|[$!#`W&9:!#`W-8!#`W-!sN$!#`W+8uQ3c!#SI&!t1$;!#`W+98!#`W499!#`W>9!$O\$!#`W390!#`W8!uq+8;f?Q3l!#`O1!sE$O2Q3kO3eS9!#`O&8;O2S9!#`J390Q!#`B6!t2+!tP$9<Q9!#`B4!sa&!#WD%=!sZ+!#`B28}Q!#`/28~O2S9>!#`/-!sL%!#`//8~!#Ud$9?!#[1$9!%7$&8~!#`/-8~Q9:O3S9A!#`/-!sc$!t+&!$fO&8uO2Q!#{u4!#`#$9B!#`#&9A!#`#+9?!#~a$9C!#_u,!s3$!#_u+8~!#_u'9:!#T-$9D!#_u-8u!#_u&9E!#_u/!u1$!#_u,9EQ9D!#_u'!s]%!#_u78~Q9?Q9B!#_u'!ue-9B!#_u,8~!#Ag'9B!#_uB!w]%F!wE,!#_u'9G!#_u39@!sN&9:!#_u,9H!#[Z@9?!#_u98uO1S9IO2S9JQ!#_ef8~Q9J!#_eo8}Q9I!#_eRcQ8uQ9;O<OBS9K!#_e%!#_K29Lf3O4Q9H!vw$!$[q&9:O2S9M!#_KI!uf%9KO<S9Nf5O4Q9M!#_K%!#Wvv!#_8u!#6J$OO3S9P!#_8M9P!#_8$9Q!#_8f!tS%R!#_8'9R!~0&S!#_8r!|w/5mO2S9T!#_8'!#O#06t!#5I$1h!|N$!#^}6!#73%!#^}3!~^1!#^}A!~^%U!t6$G!#^}39@Q9HQ9Lf4!zi/9MQ9Nf6!z,&!#^}~!#^}c!ylJ!y^&!#^}\!yT'9S!#^}r!wb&T!#^}<!y>-!#^}7!y>'!#^}2!#8v1!#^}0~!#^}-}!#^c-|!s3/{!s3/z!#^}29V!#^}<!z7%W!z7&!#^}2!z7+5!z757!z7%!#^}~!#^}~!#^}~9O!#^}~!#^}=8u!#^}i9:!#^}~!#^}'!z7&T!#^}E9V!#Hz%!#76-!#^}6!#76'LQ9V!#^}7!}$1!#^}?!#Hs&!#^}0!s<$!#^}6!sU-!#^}1!tB0!#^}4!#IH+!#^}/!uB+!#^}4!t9,!#^}R8n!#^k-wO2S9X!s8/}O2S9Y!%NY$9Z!#_';s!#[#&9[!#S|2p+01AO2S9!&/-?u!sg+]!#_-0p+01@O2S9!&/8'!#_1&yO2S9_!uA-d!sh&`O4O4S9aO4S9b!#_7Gv!tL+c!#Tw&S9d!#_:;r!sU+!&-u%fzO2S9!&-t,97!sG&g!tZ%h!#_=At!sx+!$Ap2~O2S9!$Ap9q!s\+!$Ap&xO2S9!$Ap,8f!sG&mO4S9n!#VQ,!#\U+!#_=C!#_F4!s+%8O1S9!$AU'S9p!#_C39q!#_C%9qO2O3S9rg024DS9s!%Z#+!$A#-9!$AE%!sA&5!%Oy$E!#Nu$!%P7'i!%P7&i!s{%tO4S9u!%Y}/!xf/!wC59!#de$pO4Q9jQ9nO4S9vO4S9wO4S9x!$A{9!#`4/9y!v]5!%Yx19rO2S9z!#_^18|O2Q9z!#_^29r!#_^@!uV$!#_^${!#_^-!s^$9{O3dQ!%YsR9mQ9!$@W%9!$@W$S9|!~@,9i!~$7BO2S9}!sn1c!}h+!~B,aQ9fQ9!|V$~O4S:0O4S:1!}CB!#4%%S:2!}<+:3!}<,9[!{L&{O2S:4Q9!&,h$:5!xN4]Q4Z!xN&!#3=&9eQ9_Q9`O4S:6!{n-!x7-2!%Z,-pB!%Z$$KQ4LQ1q!#cC+9tO3S:7O3S:8!s?$qQ1:Q:8!%fJ,p!%2D$:9O2S::!sK:!%v9$qO2!{-%2Q::g0250S:;Q1qQ2K!t8$Q3t!sv'O6!#W[&!%h\%O1S:<Q:9Q1pg026:S:=Q1pO1O6O6!%\%-!{8&!zq7!#jg<!#j^,!~V0FQ!$M$-!~D$:!&ET4:?!~W&:!&EO$:@!%u=2!%[P-:!&E0&:A!sD&1^!$N<$:B!sL&:B!~`$9tO5S:C!%eI;!#:A-!yE'!$ol+2S:D!{8'9\Q9aO4S:EQ25Q!~X$:F!%\R<8zO1S:!&'R+2S:H!~`7S:I!~c0:@O2S:J!~c29yO2Q:J!~c3:@!~cA!uo$!~c$:K!~c/!s^$:K!%tv4!#kC'xQ!zp%L!%th$!v1+Q!%tn@:A!%tn'!}s/!}$8!#6P'^Q:6O4S:MO4S:N!%tq19y!#i:22!#i:3:IO2S:O!%tq%1!#SS$Q3?!u+,:L!%[[6!$uG/O2O2S:PQ3mQ:L!si$!%D]'!$q0$!}I&L!}I4x!}I,!sA,w!s9'3sQ1x!}T0!sA&6g026[!t2$?Q62O3!%tI&:O!&$@0!y}&!yV7!}EC!}K5!#=;65UO1S:Q!}?%R!s,%S!}Y5T!s95U!}l'U!}E%V!&$'6JO1S:W!}t-T!}t'X!#=N&!~:/S!#=i%7vO5S:Y!}q0!}3%!y_0!#BT,9eQ:DQ!#Ay$Q2lQ9v!#8>$Z!#=79!}U,S:[O2S:\!}X9]!}X1VO2S:^!}X2:HO2Q:^!}X4V!}XBY!}X+_!}X0VO1Q:_!}X>oQ8!vb$`!}XRX!&Ch7!#=_1!#5M'S:aQ9}Q!#<}$bQ25Q!}X4:H!}XF]O2S:c!}X,!#WO/p+01F!#WR,p+01E!$~J-+01D!s62C!s62B!#W^1Q3a!~]-`f6Q!~:&`!}U$DQ!&f[-2HO1S:d!xx%eO1S:fO2S:g!#PR%7y!~],`!~B-L!$Bf$:hO2S:i!s?&:g!sS9!#32$oO2S:j!$VI&:i!~}$o!$VA,!s|'!#=S-:<Q:h!u,'BQ1!$`\%2S:k!#n?%:kQ:hQ5f!sH$!sE$3O4O6O6g027cS:lQ1DQ:fQ1K!$W2+:fO2O5!#3{'c!#3{1!|C%!{y7!$&'?!#3f1!s82!#>Z-!s;'!%['&S:m!#3a-n!#3r0!s$5S:o!#4+&o!#3U$pg028kg029W!#>s6n!#JJ/!#4@/m!sA,11Q1tO1S:q!#32/12!s=&r!tN,sQ2@Q:qQ:!$+8$:tO4S:!#Jv&!v_&30Q1:g02:IS:vg02:gQ19!zX+!#9v+3O1S:w!#?25!&F@+S:xO2S:y!$+_9FQ8yO1S:zO1S:!#KA'S:|O2S:}n010!s#$20000S:~!#KUC:pO2S;!$et2:\O2Q;!$et3:p!#5>A!#KU';!$et/!s^$;1O3dg02;TQ!#KT4:!#T@3!#IY1:DQ9kO4S;2!#8D$:MO4S;3O4S;4p,1Ff0!#I#=5!wg%Q:w!#4|&\Q3;Q:q!s2$t!#3P$!s?+PO3!vf-101Q:~g02<^Q:wQ:[Q:xQ:|Q2O!y'$t!|v'xO2!s1'|O2O9O4Q5eQ30!tC$1g02=l!vg&!y8$>GS;5!#36$!#E`-;6Q;6O2S;7!w0&S;8!s]&;7Q2DO3S;9!#`/$Q;9Q;8!s2%g02>dQ!s[$!#a;%g!s\'5!%Zf$!sb$Q2}Q1Nf2f!t#$:!sn&!s;%1f0!sG%!s[%2f1!s[&!sL%S;;Q;:!sF,3!%He'!tP+?F!t9%f0n20!v_'1!zH$00!#un$!%\-%!ts&;!#b=$6!s+$4f0Q!ut$!#nZZ!#eS?\g02?fS;<!%@a+!#mMD!v7%0f0!u[$12;!tq$O1!#cS@O3i2H1H!s3$HO4Q;8e!xg'w!xA$eO4!|a'1Q:wO3g02@M!s6&30g02@iS;=!#`@&!#T_C`Q9_!#T_%^!#T_$;>!#=~,]!#=~,;?!#Tb+CO2S;@!}&12!#Tb+!#T|'aQ!#S[%S;AO4S;B!$4kC!#V>%S;C!$4n4!#?]$9eO4S;D!$4j4!#_P%p!#V4-9[!#V4';EO4S;FO4S;GO4S;H!#6|+f0Q:yQ!#5Y2!~s+3!~s-!%1r$2!#;M+!#3I$Q:}!#3J4!#RiE!s52F!sA:2Q!#9L$S;I!#:},;JO!#;82;K!s95!&ov$8Q;!&ov$;M!#HQ513O1!#;4+!sl$!sR$N!#HN5!tE$!&IS/;IO1S;O!#_'%;O!sb%PO5S;Q!#S_5:!#eF%!%B`$2S;R!#Dm$;SQ25Q!#7?$!&9k::!#^q-;U!#7_6S;V!#:E/;MO2S;W!#:E2}O2Q;W!#:E2;M!#:E@!uG$!#:E$X!#:E-!s^$;X!#H]42!#H]+!#[7';PO3O3S;Y!#Hh&2raQ!#Hd@;Nf0Q;H!#G~0}!#G~23!#G~3;VO2S;Z!#G~%2!#G~5G!#G~1F!#G^1!#H6F!#x^/;[Q5?!uJ%;Y!&I$6!%HJ'!#R]$mQ;Y!#HA,5O1S;\O2S;]!#qX+5!#Sh-;Y!#H1/;OO2S;^O2S;_!s?&;]!sS8:j!z[%2Q;_!#G~+;P!#G~'!sD$!#G~0;^!#G~/!sf%S;`!#G~%;`Q;^!#G~+;O!#G~&Q!#Gy$;\Q1KQ5?!#=v%;\!#Gy-;Z!#Gy0!{\&!{=7!#TvH!#G|:!s/$3zO1S;!&\Z%S;!&\P4;!&\P4;d!#3C&d!~3%e!#3C2!#jp'1^Q!sg$!sM$f!#3>6b!#3>%43O5S;g!~x0!~Z%!#8a4:2!#32&3s0iO2S;h!#fE$;iQ2hQ;2O4S;j!#C\+kO4S;l!#_\<:!u{$!#Jf+2S;n!#3K8o!#3K0eO2S;p!#3K1;UO2Q;p!#3K3e!#3KAg!#3K'q!#3K/eO1Q;q!#3K?4<O3S;r!#3@&3s0i!#3ABf!#U#1;?Q;RQ;BO4S;sQ25Q;G!#T`1;U!#3`EoO2S;t!#3`-;[Q4@!tb&;r!~Y;!%T6$!~Z+r!~Z-6O1S;uO2S;v!~;&!&T_,;r!~U04!}>$wO2S;x!~U'v!sS8:j!&U4&;x!~U,!&U+%!sq'!~U3w!~U0!sf%S;y!~U'yQ;w!~U,42!~U3u!s=$!$En&;u!~U0t!~U2!zn%!zG7!#?%K!~U=!'1^,;z!~?5!&aZ4;|!~R'|!~'%}!~R3!%8~-;!&`y%S;~!~R7z!#>j&MO5S<0!#>L8;R!#CO3!~R'1iO2S<1Q2_O4S<2Q9\Q9~O4S<3O4S<4!z|$kO4S<5!#>o9!~J0<6!~J8<!#R60;}O2S<8!~J3nO2Q<8!~J4}!~JA!uj$!~J$<9!~J0}O1Q<9!#>o@<O3S<:!~J,1!~JD~!~J+!~9%!#6P4;CQ!#6B&<;Q2hQ;DO4S<<Q2lQ;FO4S<=!~l3n!~lE<7O2S<>!~l23j!u+&<:!~l=1!~l-<:!~l,3wO1S<?O2S<@!#>H&p!~?+<:!~l02LO2S<AO2S<B!s?&<@!sS8:j!&m,&<B!~l,2M!~l+!&lq$!~l0<A!~l0!sf%S<C!~l&<CQ<A!~l,2L!~l2<?Q1K!&mZ+<?!~l/<>!~l1!{0&!zi7!#>CE!~]/!~l4!#l%$O1S<D!~T4<E!s95!$%~$8Q<F!~@$<G!#JX5:d!#JX-!sl$!sR$H!~l6!tE$!#JX/:QO1S<!#3U$KQ<I!sb%JO5S<K!#32/<!#PG,!#>-$!{@5!$-D&!%g3%2!$^E+pO4S<L!#sO'<MO4S<NO4S<!'Cm;!vU'8xO1S<PO1S<!tz$RO!#3U,S!#3U8T!#3U/<GO2S<U!#3U1<6O2Q<U!#3U2<G!#3UAK!#3U'V!#3U-!s^$<V!#KFH<JO3O3S<W!#3`+2!#3`B<H!#?+7!#7p/2Q!#7P'XQ9}Q;AO4S<YO4S<ZQ25Q!#3`3<6!#3`ETO2S<[!#3`2f!u+&<W!#3`<2!#3`-W!#?N,7O1S<\O2S<!#K&,3f!#K&,<W!#3e/<IO2S<^O2S<!#K&&<]!sS8:j!{,%2Q<!#K&,<J!#3e'!sD$!#3e1!#K&0!sf%S<!#K&&<`Q<!#K&,<I!#3e2\Q1KQ3f!#3e&!#K&/<[!#3e1!{X%!zy7!#?SE!#3e?!s%%:!'#h,S<!'$i4<!#K?4<c!#3o&c!~_%d!#WI6FQ2HO1!#3t/!#Jp%S<e!#3t6a!#3t3eO1S<f!#3t&f!sb%gO5S<h!$+/<|!$?J:!%t4%!#3n%!#^h%S<iO4S<jQ;RQ!#@3$k!{a$NO4S<!#K_8FQ!#3\0m!#3\8!&`w0<dO2S<!&`w2<SO2Q<!&`w3<d!#3\Ah!#3\'!&`w/!s^$<p!#3\Ig!#3\$q!#3\+3!#3\Ce!#3\'!#3%$!s2&<!#80+<LQ9\Q;EO4S<rO4S<s!#3K2S!#3KEnO2S<!#Ks23e!ts&<q!#3K<3!#3K-q!#3K+5UO1S<uO2S<v!#3K,e!#3K-q!#3K0fO2S<wO2S<!#Kx&<v!sS8:j!z\%2Q<!#Kx,<g!#3K+f!#3K4!#Kx0!sf%S<!#Kx&<yQ<!#Kx,<f!#3K2uQ1KQ3e!#3K&!#Kx/<!#Kx1!{/&!zh7!#WOHF!#3K>9oO1S<!#Kr%S<!#Kh4<!'-D4<!'-D&<!'-D$<!'-D65T!#3D/!'-A&=0!#3D6!'-A1b!#3<%1b!sZ%1O5S=2!#@20k!#H@2!#WK$!#3B:4!#3B&S=3!#tS&O4S=4Q2lQ<MO4S=5O4S=6!#Wu<<QO1S=!&w/-=8!#3D7=!'-K0<~O2S=!'-K2<mO2Q=!'-K3<!'-KA!u}$O4O2S=!'-K/!s^$=;!#3DH=!%mi$=<!#3D+4!#3DB=0!$-%7!#o%$<iO4S==Q;RQ<YO4S=>Q25Q!#3D4m!#3DD=9O2S=?!#3D2d!ts&=<!#3D<4!#3D,=<!#3D+3xO1S=@O2S=A!#3D,d!#3D,=<!#3D/1bO2S=BO2S=C!s?&=A!sS8:j!zd%2Q=C!#3D+=1!#3D'!sD$!#3D0=B!#3D/!sf%S=D!#3D%=DQ=B!#3D+1b!#3D1=@Q1KQ!'Ry%NQ=@!#3D-=?!#3D0!{7&!zh7!#X>H!#3D?1J!~o$=E!s,%F!#313=!'F>3S=H!#3D%=H!~<%I!#3D2!$C}'1^Q!sg$!sM$J!#3?5!t@$2O3Q8vO5S=K!#??5!#>\$!s2&2Q!$W-2!#3%,5!#3%+L!#tx&!#3'$MQ25Q!~~%N!#?<9!~v1O!~v9P!~v0=IO2S=Q!~v2=8O2Q=Q!~v3=I!~vB!#Kr'=R!~v/!s^$=R!~v@95O3S=S!~k,5!~kDJ!~k+!~I%!w80;!#7/+!#6k%e!vf%TQ2lQ<rO4S=U!~y2=8!~yFPO2S=V!~y3c!u%&=S!~y=5!~y/S!~y,1IO1S=WO2S=X!~Z&8}!~G,S!~t08uO2S=YO2S=Z!~t'X!sS8:j!%-U&=Z!~t,8!$8c+!%-K%!~t0Y!~t0!sf%S=[!~t'[Q=Y!~t,8u!~t3W!~t$!%/9&=W!~t0V!~t2!{,%!zf7!#XFH!~t:!#oX$S=\!~T5]!s95^!~g'^!~@%_!$EF6:!#?,-!sl$!sR$`!~l7\!#?,/8E!#?,%!%ec%=aO5S=b!#3&/!~9%!s2&4!#G/0^!#30;6!#30+c!$VV&O4S=d!s,%e!#X6=FQ<P!ut%!'NC+2S=g!#378h!#370_O2S=i!#372OO2Q=i!#373_!#37Ab!#37'j!#37/_O1Q=j!#?/Ia!#?/$k!#3B+6!#3BC`!#?/1!#>v$!w>&X!$-P+=L!$-P&!vu%lQ25Q!#3?4O!#3?EhO2S=m!#3?2b!t~&=k!#3?<6!#3?-k!#3?,8O1S=nO2S=o!#?:,b!#?:-k!#3D0EO2S=pO2S=!#KD&=o!sS8:j!zq%2Q=q!#?:,a!#3D+E!#3D4p!#3D0!sf$S=r!#3D&rQ=p!#3D,E!#3D2nQ1KQ3b!#3D&n!#3D/m!#3D1!{G%!zs7!#3D9F!#3D02!s%7!s>$!#?0$O1S=s!#364t!s95u!#3I&!%Gx$=vQ!$h'-!~{0t!~{-!sA2s!#KE0_!#KE&!':C$=wO4S=x!#3>?!$01%s!xM$yQ!~h%!#>i:!~X0z!~X7!~U1vO2S={!~U3gO2Q={!~U4v!~UBx!~U+|!~U0vO1Q=|O!$gp=!}7%!s2&TQ4Z!#6&,!#B4&=c!#Ap+S=}!u|+!u]-!$7H-!$e>1!#3`-w!#3`$~!vt$!|3'~!vm'DO2S>0!sB9!{m%iO2S>1O2S>2Q>0!sK37OO2S>3Q>2!se6:j!&Bd%Q>3Q:;!}6'w!#IJ+_!}647O!#IJ0!&CL$>4!}6&>4Q7O!#IJ,_!}6+!sk/>1Q1DQ:=Q1D!$fF$g02AjS>5!yq%1O6O5!'P4$g02C8p,2rag02D!zl$9tO2S>6O2S>7Q1!'Qe%g02DhS>8Q19f0g02EMS>9Q19g02F2S>:O2S>;O3g02FWS><!$2J&!$<$&!'Qs/^!&NW&>=!t-+Q!t%$Q>7Q!s}$f0!|V$!so9N!$G,&!$9@$>>Q!$BZ%!sl'!t6$f0O2!ss%Q>=O2S>?!sw1i2I1z!s|$I!tm%!$78'!sq-f0Q!s^3!uH0!s>+!s^+f0!sS62y!sS0O2!t+%!t@%>?!vV$G]!sD'!%K]&>>O2Q!wz$!s='BQ>>!zP$Q:=Q>>!s;$!uo4!sM&>6!z8%!u52e!w64!sG4>:g02HhO6!#;`$!tt%:7O3S>@Q3s!s6%!$cA%!tO2>@Q>;O3S>A!v90!'U15!~c2=yQ!~D%S>B!~G<!#8c3!#8f-FQ<!$%`4>C!#7~%>CO2O3S>Dg02In!#DE&i!#\%,z!#7}/1!$AU2!zq%!$mR$3S>E!#7l%!t|&!uc+!#4L6!#7'/>DO2S>F!#7'2zO2Q>F!#7'2>D!#7'@!tU$O4O2S>G!#7'-!s^$>GO!$wuVgQ9!$~+$Q9\!%Wr'<iO4!#s@2;C!#s@&Q!$J5'=L!#:a$f|O2S>H!#No%!$IwD!$KV$S>I!$$u&!#O`3!$p}$=y!s<&<L!#Cf,c!#Cf-O!$U524!#8v5!z^/f0O5g02JZ!%RP&!%0+$!$Ah1H!$Ah1G!$AH1!$AxF!$Ah/>Jf4f8!$Qs?!$Qv4!&_J-2O2!&_9-!%AkC!$RN@Q6`Q!&Z<$7=Q!&Z1,!%9}+!sfE!%9c'7H!sf+!%9PH!ue'hf0Q1]f1!#;~&1hf1!&X@$1KO!%Ar1!%8y$f0Q1D!%8e&LOO3!$SsA8!%59$!xW+!#H@&4}Q>!$Mq$2O4!$VQxQ;<!vA'I!w%0!$VWJ!t|$Bf0!v'$!#E+%!$Vg'1D!$VgB!sm%Q1DQ73O3!#<9%73!s:$!v2$6!v2$f0O4!#;^$f1Q1Df0O6!sF&5!vR&DO4g02KdQ1AQ3Qg02LjS>KQ!#3n$!s/~!s/A=!s%$!$]^$Qf?Q2PQ1n!~B$p,2sp!+L<,>f=f<p,3s0ip!$6_%q!+Ix$f8f7f6f5p,3s2!sC$3!s+$4!s+$5!s+$6i!+Ji>4f3f2f1!+Ji%!#8f40!#TE,>LO3Q1g!%=w+f0!s7&!+P,'!s7'XQ1Af0O!&\t$!wS$0!wS,!s;$@!s;'FpQ99!s;&!s>+!%IY'!s6'!%P%%O2Q2}p,2Stp,2s!s'%O3S>MO2!s$,S>NO2i2J2m'!y/$JO2i2K2t!$`+$KO2i2L2t!'?K$LO2i2M2t!yY%MO2i2N2t!#A?$!sl$O2a7!s4$OO2i2P2a!sl%PO2i2Q2a!sl%QO2i2R2a!sl%RO2i2S2a!sl%SO2i2T2a!#7r$TO2i2U2a!&e$$UO2i2V2t!sB%VO2i2W2t!sB%WO2i2X2t!$b8$XO2i2Y3ms!uI%Y!#;`EeQ>H!#;`$;@!#;`?!#:v+!%;>%>O!#;q'2!$_5&EO2S>!#M%'LQ9jQ9i!#;tG:4!s|&Q!#;t;]!#;t3!tF+DO2S>R!#<%+9Y!#<K%!#Mz'!zs56!zs/Sg02MDS>TQ!~O~!~OT!x-E!w\,}!v^&U!v4,LO2S>V!$93%!s;'RO2S>W!xYI!s[+JO2S>!%98%>Y!xf5TO2!wC'!w\-NO2S>!+NQ,>R!sh&[O!%}#Kp+01KO2S>!&]>$!y3;!t2,P!t2&!yD>SO2S>!#cG&=c!s?,MO2S>!%Fu,;@!ss&`!ybBE!#G?,>LO3Q>N!#Bu%J!s-&K!s-&L!s-&M!s-&!sN'O!s-&P!s-&Q!s-&R!s-&SO!~y+!~s'!~m'!~g'!~a%S>a!}@$Q!{2~!{2A!{%\!&bi%>bQ!x\'!w`+QO2S>c!ztRIO2S>!%L$%>e!zt+!xi,LQ>_Q!xK'!zL9>Y!z1;>!#I44>W!sH'cQ>VQ>U!yMBD!#Mf-!#=p:!zp$!#=s~!#=sL!{?~!{?=p+01D!{4~!{49!{'\!&av$S>fQ>X!{'2PO2S>g!{'RHO2S>h!s{&i!{',W!{'-!z%,!{':e!{'<`!{'5c!{'-\Q>b!{'BC!{'KR!~#$!{-~!{-~!{-^p+01C!z~~!z~0!zu\!&=A$S>jQ!#60%!z@,OO2S>k!zuRGO2S>!${I%>m!zu,c!zu-!ys,!zu:i!zu<U!zu5g!zu-XQ>f!zuBB!zuKQ!}q$!v#$!zx~!zx~!zxT!%>L+!zt~!zk_Y!yn&nQ!#5p%Q>Z!z^RFO2S>o!sn&p!z^,g!z^-!y\,!z^:m!z^<b!z^5k!z^-dQ>j!z^BA!z^K!zY&+01N!z^2!x6+!ze~!ze~!ze;!z]~!zT_!#SN%S>qQ!#5O%Q>_!zT@>]!z6,k!z6-!y4,!z6:p!z6<f!z65Z!z6-hQ>n!z6B@!z6K!z1&+01M!z6;!z?,!z=~!z=~!z=0f~!z-p!y}R>QQ!#4]%Q>V!ylA[!yl,Z!yl-!xj,!yl:]!yl<j!yl5_!yl-lQ>q!ylB?!ylK!yg&+01L!ylDp+01H!yo~!yo~012Rf}!ygg!y^SO!#Xq&Q>!#ua@>`!y^,_!y^-!x\,!y^:[!y^<n!y^5V!y^-oQ>Q!y^B>!y^K!yY&+01K!y^HGp+01F!ya~!yaxf|!yY^!yPSI!#`O&Q>X!yPAU!yP,V!yP-!xN,!yP:`!yP<q!yP5!$5l,>PQ>O!yPB=!yPK!yK&+01J!yPHFp+01Ep+01D!yS~!ySnf{!yKU!yBR;C!#dj&Q>d!yBAb!yB,\!yB-!x@,!yB:U!yB<Q!yB5X!yB-RQ>I!yBB<!yBK!y=&+01I!yBH!y=%p+01Cp+01B!yE~!yEdfz!y=L!y4R:2!#nm&Q>h!y4Af!y4,X!y4-!x2,!y4:b!y4<O!y45d!y4,;@Q;C!y4B;!y4K!y/&+01H!y4H!y/-p+01Ap+01@!y7~!y7Zfu!y/C!x~R9c!#lj&Q>l!x~Aj!x~,!w|+L!w|/!x~:f!x~<I!x~5!sH+cQ9}Q:2!x~B:!x~K!xy&+01G!x~H!xy3f~!x{]y!x{rft!xs:!xjS]!#jQ&Q>o!xjAn!xj,!wh+L!wh/!xj:j!xj;!yJ%!xj1l!xj-\Q9c!xjB9!xjK!xe&+01F!xjH!xe0f}!xg]xfw!xghfs!x_1!xVSi!#h2&Q>P!xVAq!xV,l!xV-!wT,!xV:n!xV;!y6%!xV1o!xV-^!$,2%!xV>8!xVK!xQ&+01E!xVH!xQ,f|!xS]wfvfu!xS^fr!xK$!xBS[!#ea&Q>R!xBAQ!xB,o!xB-!w@,!xB:q!$2+;c!xB5P!xB-!$3?+!xB<7!xBK!#IX,!xBH!x=&f{!x?]vfuftfs!x?Tf6Q5Z!x-&>S!uMA!#Ec-!#`OC!uH&fz!uJ]!uH$fr!uJ<!$6O,O3S>rQ!$>D/6O3S>sQ!$>G/!s:$tQ!$>J'6O2S>uQ!$>M'6!$>M+S>vQ!$>8'6!$>P+S>wQ!$>S-6!$>S&S>x!s9+!$>V%S>yO2S>zQ>MO2S>{O2S>|O2S>}O2S>~O2S?0O!+a<$QQ>SO2Q>reQ5ZQ>sQ?0f9!s1$tQ>~f8!s1$uQ>}fD!s1$vQ>|f0!s1$wQ>{fC!s1$zQ>M!s/$xQ>yf<f=O4Q2y!$@$+O!#@%'!s$G!#=>%>aO2eO4Q;=Q1Ag02M^!y78!y$-!xa\p,1F!xM$!&s+%!,q7&1!,pZ/!,pn$!,p`9Q1p!$L7%!zQ+1m!us$Q!,ku&RQ>SO3ei2Z2STpB212Z!s+$Hi2[2FR!s2$[OBi2\3sfE!s5$\OB!s$3Q:wf0O6!s`%!s;'i2]4Heqm!s<$]i2^2m!+C'$^!t6%i2_2WM!s2$_i2`2MU!s2$`i2a3dWD!s3$a!tO%i2b3GO!tn%bi2c5GUAR!sH%ci2d3dS!&_V$di2e9diet_hull!s9$ei2f3dHd!s3$fi2g3dH!s@%gi2h3dH!t1%hi2i2C!%{z$ii2j2MI!s2$ji2k2H!&`b$kO!s-%]i2l2m!$M2$!sq%!vR%_!s+$`!s+$!u/&!s+$b!s+$c!s+$!tV%e!s+$!+Ii$g!s+$!+G`$!$Nr$j!s+$!t<+!s+$!vR&!s+$!t6t!t8&!xG$Q!%~6-!,qy$!,qn5qQ!,qJ<U!,p%N2!$uv'!,A+-!zP$m4SPH!wL%!+`J$Z!s+$_!s+$`!s+$j!s+$c!s+$bi2n2FC!s2$!+d4$[i2o3x3!$H{$oi2p3x3!$Hz$pi2q3x29!s3$qi2r3x28!s3$ri2s3x2!#8`$si2t3x2!sZ%ti2u3x1!sZ%ui2v3x1!sZ%vi2w3x1!$KK$wi2x3x1!$KJ$xi2y3x1!$KI$yi2z3x1!$KH$zi2{3x1!$KG${i2|3x1!tC%|i2}3x1!u+%}i2~3x1!tP%~i302x!t5$30i312x!t4$31i322x!t3$32i332!+P+$33i342w!t>$34i352w!t=$35i362w!t<$36i372w!sV%7i382j!t:$3!uP%lo").
Qed.

    (** [__syscall_ret]'s fast path inline, returning to [ret] *)
    Ltac sysret_fast ret :=
      zstep; zstep; zstep; zstep;
      let Hr := fresh "Hr" in (if_cases Hr; zify_cond Hr); [ | exfalso; lia ];
      zstep; replace (ret_pc (Z_to_bv 64 ret)) with (Z_to_bv 64 ret : word) by (symmetry; apply ret_pc_even; [lia| reflexivity]).

    (** the retry loop from        : the last writev of [iov] returned [c] < rem *)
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
              F (Z_to_bv 64 (addr! (AddrP.f___stdio_write + 0x120))) fc None m1 (seg_rom psegs)).
    Proof.
      induction fuel as [|fuel IH]; intros until x31; intros IR FR FC GOT GUARD MI MU WM ST Hc TOT.
      { cbn [stdio_write_loop]. apply implM_unr. }
      pose proof (bv_unsigned_in_range 64 sp) as SPHI. unfold bv_modulus in SPHI. cbn in SPHI.
      unfold got_ssp, ssp_guard, STDIO_WRITE_DEPTH, GLOBALS_TOP, frame, file_cells in *.
      (* the continuation after the ecall: __syscall_ret, mv s3,s4, beq a0,s6: done (ok_path) or around again (IH) *)
      Ltac cont IH total iov' FR FC GOT GUARD MI MU WM ST DATA :=
        let rsp := fresh "rsp" in let ans := fresh "ans" in let Hdec := fresh "Hdec" in let ci := fresh "ci" in
        let Hans := fresh "Hans" in let Hcase := fresh "Hcase" in let Keq := fresh "Keq" in
        intros rsp ans Hdec; apply dec_writev_Some in Hdec as (ci & -> & Hans & Hcase);
        replace (iov_total iov') with total in Hcase by (rewrite ?iov_total_1, ?iov_total_2, ?zlength_skipn; unfold zlength in *; lia);
        apply implM_from_evt; sys_nret;
        sysret_fast (addr! (AddrP.f___stdio_write + 0x118))%Z;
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
      - (* one iovec left: iov = [b] at q+24 *)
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
            (*         the #2049 NWritev at_node bounds the total by MAX_RW_COUNT *)
            try (rewrite MAX_RW_COUNT_val; cbn [map concat length]; rewrite ?app_nil_r, ?length_app, ?length_to_bytes, ?length_skipn; unfold zlength in *; lia);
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
      - (* two iovecs: iov = [a; b] at q+8 *)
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
        + (* cnt > iov[0].iov_len: drop the first iovec *)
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
            (*         the #2049 NWritev at_node bounds the total by MAX_RW_COUNT *)
            try (rewrite MAX_RW_COUNT_val; cbn [map concat length]; rewrite ?app_nil_r, ?length_app, ?length_to_bytes, ?length_skipn; unfold zlength in *; lia);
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
        + (* cnt <= iov[0].iov_len: advance the first iovec (it may become empty) *)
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
            (*         the #2049 NWritev at_node bounds the total by MAX_RW_COUNT *)
            try (rewrite MAX_RW_COUNT_val; cbn [map concat length]; rewrite ?app_nil_r, ?length_app, ?length_to_bytes, ?length_skipn; unfold zlength in *; lia);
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

    (** from the entry: prologue, the iovec array, the first writev *)
    Lemma stdio_write_body : forall (x5 x6 x7 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
      implM psegs (stdio_write (St:=St) fd buf s) st POST
            (MS (mkR ra sp gp tp x5 x6 x7 s0i s1i (Z_to_bv 64 Fp) (Z_to_bv 64 S) (Z_to_bv 64 (zlength s)) x13 x14 x15 x16 x17
                     s2i s3i s4i s5i s6i s7 s8 s9 s10 s11 x28 x29 x30 x31)
                F (Z_to_bv 64 AddrP.f___stdio_write) fc None m (seg_rom psegs)).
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
      (* the continuation after the first ecall (return address        , test [bne a0,s6]) *)
      Ltac cont0 total iov0 iovp iovcnt FR FC GOT GUARD MI MU WM ST DATA :=
        let rsp := fresh "rsp" in let ans := fresh "ans" in let Hdec := fresh "Hdec" in let ci := fresh "ci" in
        let Hans := fresh "Hans" in let Hcase := fresh "Hcase" in let Keq := fresh "Keq" in
        intros rsp ans Hdec; apply dec_writev_Some in Hdec as (ci & -> & Hans & Hcase);
        replace (iov_total iov0) with total in Hcase by (rewrite ?iov_total_1, ?iov_total_2; unfold zlength in *; lia);
        apply implM_from_evt; sys_nret;
        sysret_fast (addr! (AddrP.f___stdio_write + 0x90))%Z;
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
      - (* nothing buffered: iov = &iovs[1], iovcnt = 1 *)
        replace (zlength buf) with 0 in FR |- * by (rewrite Ebuf; reflexivity).
        rewrite !Z.add_0_r, !Z.add_0_l. rewrite Z.lxor_nilpotent. change (Z.b2z (0 <? 0)) with 0.
        zstep. if_cases Kb; zify_cond Kb. 2:{ exfalso. lia. }
        zstep. zstep.
        replace (sx32 (Z_to_bv 64 fd)) with (Z_to_bv 64 fd : word) by (symmetry; apply sx32_small; lia).
        zstep. change (0 + 1) with 1. zstep. zstep. zstep. step_ecall.
        split.
        { at_node_red; split_spine; try reflexivity; try lia;
            (*         the #2049 NWritev at_node bounds the total by MAX_RW_COUNT *)
            try (rewrite MAX_RW_COUNT_val; cbn [map concat length]; rewrite ?app_nil_r, ?length_app, ?length_to_bytes, ?length_skipn; unfold zlength in *; lia);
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
      - (* buffered bytes: iov = iovs, iovcnt = 2 *)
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
            (*         the #2049 NWritev at_node bounds the total by MAX_RW_COUNT *)
            try (rewrite MAX_RW_COUNT_val; cbn [map concat length]; rewrite ?app_nil_r, ?length_app, ?length_to_bytes, ?length_skipn; unfold zlength in *; lia);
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

  (** The published contract (argument order and premises as the cjson original, with
      (i) NO size premise (cjson: < 2^62): the model itself is [munr] beyond WRITE_MAX = 2^26
      = rw_bytes_max of the writev node, (ii) GLOBALS_TOP (       ) for the image top, (iii) the
      buffer's separation also from FILE+32..+64 (or [buf = []]) — the retry loop re-reads
      the buffer after nothing but frame stores, but its footprint claim covers the FILE
      fields written at the end). *)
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
      (bv_unsigned sp < 2^47) -> (B + bufsize <= 2^47) -> (S + zlength s <= 2^47) ->     (* spec 2026-09: access_ok *)
      (s = [] \/ ((S + zlength s <= lo \/ bv_unsigned sp <= S) /\ (S + zlength s <= Fp + 32 \/ Fp + 64 <= S))) ->
      (buf = [] \/ ((B + zlength buf <= lo \/ bv_unsigned sp <= B) /\ (B + zlength buf <= Fp + 32 \/ Fp + 64 <= B))) ->
      implM psegs (stdio_write (St:=St) fd buf s) st
            (stdio_write_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Fp flags B bufsize wfn fd mode lbf tail
                              (zlength s) lo canary m st)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 AddrP.f___stdio_write) fc None m (seg_rom psegs)).
  Proof.
    intros until canary. intros FC BUFB SRC -> -> -> FD ST LO GLO SSP MI Fp0 FPLO FSEP1 FSEP2 B0 BS0 BUFLE BShi S0 Shi SP47 B47 S47 SEPS SEPB.
    eapply stdio_write_body; eassumption.
  Qed.
End StdioWrite.
