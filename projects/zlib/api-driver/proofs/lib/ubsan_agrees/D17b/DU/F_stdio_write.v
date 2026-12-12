(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]













































 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac ITree Nodes Decode SysStep MonadX.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg F_syscalls StdioFiles Stdio_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_F_stdio_write () := KReplay.lz_vm "#$BsI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00!sH<4list00C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees3Lib4Step8rw_cellsC:!slU4D17b2DU5DUImg5psegsC56Stdlib6ZArith6BinInt1Z3addC!w>@;bv_unsigned!wE>Z03!vxG1C<!uH]=F_stdio_write:StdioWrite4Body5frame!vP_!sx%Files:file!wJ&!x8V4Spec6Prelim7zlengthI!v[?0!u-`F_syscalls7got_sspK!z]A2I!z]Z5Cells4cell00K!skf1!z<A7Z_to_bv!v=j9ssp_guard!v?B1!}v[3Mem7mem_inv!sj[5Frame5munch!#3n<prod!#5h-!sF81!~X=sub!~-@2!u5bwmono!sja3stk!y6AD!#4L,_in_range!vR25Logic3and00!v,<2le!v+@!vg=2lt!trA:bv_modulus!v,[8StepFast;sf_evt_ste!~B>uni!{%^!wB&mkRK!#;MB!y:\8PropExec7seg_romK!#>;C!#30AD!#30%_obligation_1K4ELinuxProcessSemantics5Riscv5Instr5instr06!sRHmsize04!wA=bool!wA]6MState2MS!t\A7Prelude4tree02!sSO1!xCD!sH3!|N%2eq01I!s@;0C!tQ:?!s<2>!ta$!sE+:fetch_wordI!vrA0!w:B2!tPZ8is_ecallI!yBM!ud<!w7&DecodeC:d!s-$_any!~Wd?sf_install_loa!#C;A6bv_addC!y-Isext!v|<3nat!#G\-!sE71!#5WDextract!#6b=N01!x1K6BvBase@le_bytes_to!yY$K!xqY>machine_result01!xyA3Sem4core00K!sOJ1!wPI9bvmap_setI!u@Y=!u@'state!#KL\!z50load8_direct!#Cyf2!skg5!uQd=sf_addr_ztobv!#=u;6of_natC!#5P68eq_trans!#;Mc9b_addsext!#PG_D!#AB'!#;T&add!vHd6!vH$2!snd7sf_refl!vj<ind_r!vjd5!ul`!vf$F!vf7_rC!~MD5alu64!#?1Galuop!#>i\!#Ax+alu_add!#@zM:!x9d8sf_congT!tDN7!#=8Y<write_to_mem!u0[3Mem2wa!se_3le8!vWd@!#=^,store!#;:Q=!zO$!#;?&!t]h!tU$!#8/&I!#>#?!#]m`>!#]m&_boun!}X\!#8U$:!sp%size!#RB<pow!#6N`!#Tx%!vB%_c!w;$!#GE74True!~+]!t<$A!v>+!t=%ok!vAa5c!v<$!sj`7cell_at!sla6c!zm`!yT2!~n$!t_a8!uM$up!zC\3TacA!wm%lb_of!{9&!#Mr;!#a:$!t<fu!t<-!st^5dfact!sh_?!{z&tx_introK!sr^4ibnd!#Q/93and!#Q09!}'%0!#?677f_equa!#?S86eq_sym!#3?;9add_assoc!w&`ib!}z^3Tac9!w&+!sl_@!|H+frame_h!#Tu8or00C4!v0&9micromega;ZifyClasses7rew_iff!sMB5mkre!#Cm9if!#D3&!si@6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!sKB9and_morph!u1Ceq!vB$!ys24Znat5Nat2Z9is_nonneg!z@<>pow_po!sND:pow!sJ&I!te5:ZM!tp,!s_$!yQ$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'!z17!su%5eKin!#[]=uni!t\?4ki!#3Z$!t|D6!sJF4K!uHL!tA77EnvRing5PExpr03!sIE2!sIE1!tbD3Op203!w$<8B!u&&C!yQ@CZ!sT$Checker_s!#;0$!sX?=!sX0C!ye<4fi!#:e]Mem:!#<F$_le8K!t`@!{e02!vWD5Psatz!y08!sO82!tLN1!}3@3!sD@!yrF4!{4F3!#9E^6wds_okI!#;`^wdesc!#y8\!sj-1!uA_>munch!#E#$_w!#KX\Frame;wmono!#Et`3Tac;stk!ta&h!#SeM!#QR\!#VH&8!#VH%i!#9d;7add_0!#ZB]!#\A04!snj!#rFN5!sRG;branch_cond02!#IL;4negb!#fYH6bv_eqb!ugd!#Yo&1!spd<sf_!u]&pc!#C275proj2!#Sd<eqb!#8%'4Bool!s'$>negb_false!#A=6!#e/+eqb_eq!#:bH1!#I=;!#97]4Exec3ev!#eJ`@!#aY&lit_self!}>d6v!}<%!#pc?9bv_!#c&$!#riEn!sKFnot!#cfD2w!#zzb6ret_pc!slb;!sl%_fold!t_cw1_lit!#3IM4!#8vastk_release!zy`8evt_don!$-o82ex!#{{3!s@,1C;!tHU!$<7C@!s=-_post".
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
              F (Z_to_bv 64 (addr! (AddrU.f___stdio_write + 0x94))) fc None m1 (seg_rom psegs)).
    Proof.
      ltac2:(KReplay.run1z (kr_t_F_stdio_write ()) [] "#-&pp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q10Q11Q15!s\%<O1pB1!t=$=g002]S1>Q1<O1S1?Q1:!s%hg003=S1@g004CS1AfIg005KS1Bg005hS1CQ19p,2spO2S1Dg006RS1E!ua270S1FQ1FQ!ug'GO1S1H!s2%IO1S1JO1S1KO2S1Lg007UfHfGfFfEfDO5O4Q1@Q1AfJp,2Fpg0095p,5flagsp,4wendQ1Bp,!tb$:GS1Mg00;OS1Np,3bufO2O2S1Op,1Bp,3wfn!s0%7bufsizep,2fdp,4modep,3lbfp,4tailO;!tH+Kg00;mg00=<S1Pg00=\S1Qg00>aS1Rg00?fS1SQ19g00@LS1TO2S1UO1g00A]S1VQ1QO1O3!sv+LQ1TQ1PQ1QQ1Rp,6canaryO1Q!sQ+S1WO4g00B=S1XQ1AfMO2g00CAS1YQ!tQ$DES1ZQ1NQ1NO2S1[g00DeS1\!s9%g00EES1]Q!w[$EbS1^Q!w+%_O2Q1DO4!tN$[Q!sW'!va$2FpQ1^Q!z@%`O2S1a!s>0!zS$bO2S1cO4!t{$[!uN$3S1dp,1mfNO3g00F@S1eQ1A!s9$O!s9$GDS1fQ1AfPp,2loQ1L!uU$HF!yV,g00I9S1gg00ITS1hg00J0S1iQ1D!sC$JNS1j!uF%JjQ19O1O2!s?$KSS1k!t=$4POSTg00L`S1lp,2stO2S1mg00M@S1nfLQ!wl$Q1LO2S1op,2gpp,2tpfKfJfI!sD'MQ1Np,1sO2S1!{?$q!s@%!v#$O2S1r!z^,fCfBfAf@f?f>!sf'^!~L1!{a%!s2+!s8/F!s21!|,&sO1S1tO1!s$7S1u!s3/vO2S1wf=p,2s7p,2s8p,2s9p,3s10!s+$1f<f;f:f9OOp,1F!tr4!tl/!s%8!tr/!to&xO1S1yO1S1z!tY,{!s,%|O1S1}O1S1~!u002S20p,2fcg00NBS21Q1:O1S22fRg00NdS23Q1A!|B$OmS24Q11!zG%25!t|$!tv;F!s+1!s5/2!sY4yO1S26!tw$2!t&$8!u6+29!t}0!s9$:!s95;g00PPS2<Q25Q2;O2O3S2=g00QCS2>g00QoS2?g00R[S2@Q!u>&xO1S2A!w<'!s4$BO1S2CQ2<Q!s?%!t;$!st$DQ24!s;&1FQ14O1S2EO1S2F!sT-!{e%3!t/'2Q!yL$2GO1S2H!sH$!uV$I!sY$HQ2I!t&%JO5S2K!t%$!s~$Lg00S;S2Mg00T=S2NQ1:Q!s+@g00Tj!x&&Og00UWS2PQ1:f9O2Q2OO4Q!s5%CO2S2Q!s8/IO2S2R!sr'O!s<%!zw$!s`&S2SO4S2T!s@+gpO2S2U!tS1!s_&f?!s\+V!s8&GO2S2W!t/43s11!sR+XO4!t_+LO2S2Y!u_7!t2'A!s^+Z!s8%Q1rO2S2[!u<6!uv'S2\!t0+KO2S2]!t&8Q1w!sW+^!sU&EO2S2_!tS3;!sN+`O4O4S2aO4Q22!wm=!s_'B!s_+b!tB'qO2S2c!u468!sR+d!u4'p,2t!wG$e!t,9>!sY+f!s8&FO2S2g!sN3<!sN+h!wC,Q1oO2S2i!u6?@!s_+j!s['!#7,$1BO2S2kO2S2l!uB43s10!s_+m!wQ+JO2S2n!t79=!sV+o!s8&DO2S2p!sN3:!sN+qO4!wR%rO4S2s!#6X7!#40'~O1S2tO1S2!#7b+2S2vp,2fcQ22fRQ!#5S%O7S2wg00V9S2xQ!#Cy$25O1S2yO1S2zQ2PQ2yQ2=O2S2{O2g00VSS2|Q2zg00VmS2}Q1AQ2!uw${O3dQ2xg00WoS2~g00XOS30O2S31Q2|Q!s9%oS32Q2=O1Q30!sW%!tF$Zg00YoS33!#?F$34O1S35Q2PQ34Q1\Q!s?$Q2KQ2LO4O2S36O2Q2|Q35g00Z[S37!s{&6O3dg00[LS38!tj$!u`%fRg00\]S39!vS$rg00]BS3:Q2HQ19Q2JO3S3;O3S3<g00]mS3=Q!s%7g00^LS3>!#7F%3?!#7S,3@Q1?g00^k!#By$_T!s-%`2f0O1O4i202bspB0120S3AQ2k!#56$a2S3B!uy%b:S3CQ1=O2S3D!un$CQ1=g00bcS3Eg00cLS3FQ2A!y>$Df0!}L=!s+%qQ2p!#5k%nQ2SO4S3GQ!#59+!{O&fHO2S3HQ!#4]/MO2S3I!su1bQ2[Q!#3w$!#4w'^Q2gQ!|z%S3JO4S3K!#35B!#7N$S3LQ2cQ!~`%!~S+VQ2WQ2o!su%MQ!}i3ZQ2RQ!|v%!#5?'fQ2_Q2`O4S3N!|7%O5!|1$!x\%20!|:&2LO2S3OO3!{p'O5fSO4O2i211x!w_$1Q3Bg00d<S3PQ2wO2S3Qg00eCS3RQ1AfR!#Et%PQ1Qg00fTS3S!#J<&O1!#H3%3S!}S'iO2S3TO1S3U!#HO'Q!s7%V!sS'V!s@,!#Ac>!#CH1!s%$26O1S3W!#>u2!s$-2O1S3X!t02!#L5%!sC%Y!tM4O!s?%Z!to62kO1S3[!u1;!#L_$O2!v$+!uJ6!#A\4FQ!#CS$!|U'\!u61!t;'[!t;4!#Mj&O2S3]O1S3^!tg3!s/,S!#Gz'fd!s|/U!sP5!#N\%!x=6^!wG3!s%lG!x&6!s$M2!tz4!#Pi$!u_6g00gYS3_Q!#579!s%~!s%~!s%/@!vOF!s$0S3`!s95a!s95b!s95c!s95d!s95e!s95!#UL'2!#T3+!s$CS3gO3S3h!s:1i!v$=f!tF5jQ2kQ3<f7!#<g&QO1Q2!|o&O2S3kO2S3lg00h^S3mQ3<!#T@'2IO2S3n!s6'g00imS3oQ3jO1S3!#SX$jMS3qQ1:!s^$!|B%BQ1C!#<b$O2S3r!#J9$2!sD&3n!s]%kS3sQ1rQ2HQ2JO3g00l6S3t!tG,O6g00mHS3u!s:'Q3j!u:$N!sF%4O5O:g00nPS3vQ3QO1O;Q1kQ1AQ1mQ!#Ai%!#A:6Q24Q!#OZ>!s;+!#OZH2GO1S3wO1S3xO1S3yO1S3!#Qm+3{!wZ5|!s95}Q!#OX$3}O2O3S3~Q2>Q2?Q!#OI$!#Nk%yO1S40!#Nc+!so$2O3S4!uK%AQ!#O%-!tH$!#O%%!#Nq$!tj$42!#Nq%42!sb%3O5S44Q2LQ2M!#=U6T!#>},!#Lx%Q3]O2S45!#>~'YQ!#JS'rO4!#U^9!#Et/46!#Et74!zf$!#E_'3~O2S48!#D%$2zQ!#EU%vO2Q48O3dQ!#E@&Q32Q3~!#E;-!#D{4!u[$O4O2S49!#D{&Q37!s^%49!su$!#Dq0!#?6%1rQ!#Dg'43O3S4:O3S4;Q3@Q3AQ3]!v1$BQ!#CH,Q3EQ!#C>'41!#C>'!#Aa-!#@{8l!#@{'!#@j$S4<!#@m2vQ!#@b6!#@]'Q3PQ47O2S4=Q!#@S/!#3A>j!zR44>Q3]Q4;!#3A7^!~2$3mQ4;!#36'42O2S4?!s6+3oQ4>O1S4@O2Q!#3+$4;!#3++3r!zA%!~y'4?O2Q!~t+43O3Q!~o'!sN$6Q!~j'42Q4>!~j&!sA$!~j$Q3vQ4=O1O;g00oYS4AQ1:g0107Q2k!zp&B!w+$|Q1:f!#DR&!#fY$!#?B-O2S4CO3i221b!vs$2S4DQ!su$!sZ0!#5>%!t$%E!s^%FQ!sQ+4CQ4D!tt$:Q4CO2Q4Fg011>!#gA-1B!uO$!#6812kO2S4GQ!s{'H!v#$1B!s7%6!u7%Q4HQ4CO3e!s5'B!s5%g012RS4Ig013:S4J!us&3S4Kg013f!v''!sn,KQ4CQ1:eO3!#6>,!~f4!#Je1!~[,3IQ3J!~[%4<!~[&!~<-S!#6vAF!#6g<!#79-2Q!#Fu&S4L!zj5M!s95N!#6Q%4N!#5>$Og014oQ4J!#6&%!#6H-!sf$!#6&&AQ!#^v-!t<$!sA,!s\+40O2O3O4S4P!#6:;!#N96!xz$S4Q!v]:S4R!#UC:FQ2tO1S4S!u\+2S4T!w/5O!#6B04OO2S4U!#6B146O2Q4U!#6B24O!#6BAP!#6B'V!#6B-!s^$4VO3dg015[S4W!|<$!#5m$P!#9P9!s+/`Q2_!#Qn%]!#Qn$4X!v[-!#^]%f0O2S4Y!#Qn0NO2S4Z!w?1L!#Qn'!#R0+^!#Pw,4[!#]zD!#SN&!#Qh3jQ3HQ2f!tQ%!#7h1b!#7h+!#S7'V!#S7+O4S4\!|3'!x&,T!x&,O2i231tpB0123!}S%f0O5!}Q,!y7&!xh7!#@i<!|b5!#@i=!s>$2BO1S4]O1S4^!|e/_!|x3!s$3S4`!}0'`!}0%ag016eS4bQ2?!#@75!sy$!|p61^Q!tI$!#@R,!t$%HQ1!t$&cO4S4d!}6&!|H:FQ!|@1e!vV'g017QS4ffSg018US4g!#:Y-3`O1S4hO2S4iO1S4jg019TS4kQ4CO1S4lO3S4m!#@I-n!},1aO2S4o!},3TO2Q4o!},4a!},Bd!},+p!},0aO1Q4p!},%:TS4q!#@N-S!#@N6cO3O3S4rQ3@g01;fS4sQ3@!#9p%4CO2O2Q4mQ1=!#@`5!|65!}[2!#5,+4ZQ!|r'!{W+!t\%4T!#@M20!#@M4nO2S4tg01<cS4uQ1AfS!#@R+`Q3YQ4rQ4Cf8!#@&5YO2S4vO2S4wQ2xg01>5S4xQ3@O2S4yQ3mQ4rQ1aQ4i!#?|&r!#?|/!ys$!#?|&1a!#?|/c!#?|,!sN$!#?|+1`Q3`!#?|%1`O2S4zO4O5O<Q3vQ4t!#@#$1>TS4{!uF0f8O5Q1gQ1hQ1i!#xQ&4|!s6$!zM+g01?`S4}Q3i!{-%g01@iS4~!{O'!#v8$50Q1bO2S5!#zZ%1AFS52Q1AfTQ4jQ1R!z{%53f6g01BXS54g01C4S55!sK$!w&1g01DCS56Q53O1f9Q4wQ2|!w4'g01EGS57!sT%O2Q4vO3eS5!wX$4xQ56Q3Y!}$$59O:O7Q1X!{g$f!tY$g01FMS5:!t%$S5;O3!t}$GRS5<Q1AfU!x\253f:Q58Q59Q54O;!$$v$Q4ffUQ4jQ5;!yf$Fpg01H^S5=!s_&53O3O4g01IeS5>!~9,=!s%~!s%~!s%~!s%~!s%M4>!#9B35?!s95!#[6S!s$~!s$~!s$,S5AO1S5BQ4h!~i%K3S5CQ1<Q5;O2S5DO1S5Ef2Q2xQ2~Q2@O2S5FO6!#3Y$Q4iO2S5Gg01KSS5H!{m%!st%5Ef3Q!sQ+BQ4iQ5EO2S5IQ5!}q$J!#M}&i!}V$LaS5K!~c$NQ4iQ1aO3S5L!#6y%!$1c-!#tS42!#?S92Q1tO1S5MO1S5N!u{?O!#G52!$-%-O4O2S5PQ1;Q1[O1S5Qg01McS5R!uK%!~}'NoS5S!t}$!#7L%5T!s4'!t''2BO1S5UO1S5VO1S5WO2S5XQ21Q1NO1!s-0!t8$YO5S5Zf3f2g01P2S5[Q5LQ1g!vF&5I!#7n'!sq%\O3S5]Q1gg01PMS5^Q1gQ5^Q5^O2S5_O2S5`O2f1Q5[Q5]Q5`Q3q!$5X$!w:$^Q15O1S5aO2Q1BQ1aQ5aO2S5b!$5a+BQ1`!s<$O2S5cg01PiS5d!wb'NQ1Bf0!sF$!#E<$S5e!x<%f1O6g01QFS5f!u1$cQ5bg01QbS5g!#;+'5aO3O4O6!tn$^Q5_Q54!s2'^!s2$4O4S5hO4S5iO4O4g01RES5j!sh%4iQ5IQ5ZO4eO7g01SGS5k!wk-!sA$g01TMS5lQ1Af[!sC$;!sC'Q1vQ1Wf0f>Q4AQ4xQ3@Q4xg01UZS5m!{/&1vQ3oQ3@O1S5nO2S5o!{m&p!{P,3of0!#:?$qQ1vO2O2i241n!v2$4g01V4S5rQ5J!sy'a!|&$!|#&sg01V[S5t!vq'hQ1Nf0!#@T%!s4$Q1Ng01W@Q1hf1f0O2O1i251y!sJ$5!sP%S5u!y7%!x',!sl-`O1S5vO2S5w!s>/5EO1S5x!}H$W^S5y!xH-!xQ,!sp0!s19B!sS&!~B$g01XD!u,+XgQ1B!u,&4O2i261m!s]$6!v>%S5z!w]$wQ!tM_5z!uk$!up%!tT$!s1$O2S5{Q4hQ5vg01YKS5|Q4x!t+,3oQ3o!s|:4x!#4a%!xM'!w/'}Q3`Q1`Q4zO<OBS5~Q5EQ5!sT'5x!#G~$1N!s=%O3eOBQ51Q51!sH'1!sH,1Q51O3eS60O<S61f3O4Q5sQ5rQ5G!#6t%1aO2S62Q!y8=5u!sN$i!#Db&iO2S63!vt'~O<S64f5O4Q62Q5rQ1gQ!#DD05BO2S65!zO%66O2S67!sL5!#622H!#6Q,68!{6&O2S69g01Z0Q4|Q66!sj3!u-,68O1S6:O2S6;!sa$g01ZYQ4|Q4|Q2xp-0Q4|!vG$!s1%Q4|O3eO3!u~A65Q6;!y`m5{Q5BQ6:Q!yNN5}Q5AQ6!#Jo$NQ68O2O<!xq+60O<O6S6<f9O4S6=Q!vM$[?S6>Q5DO1S6?!xf&5EO2S6@g01[dS6AQ50!#T>&z!w:%!w|$CQ1j!sT$0O2S6D!sb&6BO2!s?&4~Q50!s7$S6EO2!$M`$!$Mf%6F!t:'!sd$GQ5^g01\LS6H!s[%f1O3pB0000i272Ha!uY$7S6IQ!sS$!t<'!s~/!sF$JQ!u#&bO2S6KQ!tg+1b!tg+51!t\3L!s|&!tL%1b!tL,!tF'M!tF0!sh0!sF$!wf%Vg01]0S6OO1Q1>Q6OO1g01]\S6PQ1Nf!{L$Qg01^:S6RQ1N!sE$^XS6Sg01_<S6T!s;'_gS6Ug01`FS6VQ6Vg01`fS6Wg01aFS6XQ!sQ&Q6UQ!sG$Q!sB%jS6Y!sB:bNS6Z!#5q$c9S6[!s1&\S6!#A&$3O2S6]g01d?S6^!yX'S6_O3S6`g01dbS6aQ!sA%1vO2S6bO4Q1lO7Q!tC9Q!t>$Q!t9$Q6b!sa&5aO2S6cO3S6dQ6aQ6]!sl&O7S6eQ21Q6VO1Q!uZ9!t8B!sw%!t>%]!ty'`O2S6fO3S6g!t~OgQ!ts%h!sz$!ua'O7O8g01eI!sg,WO2S6ig01ekf0f2Q5F!#Xe$g01f]f0f2O2Q2@!#X0$gI!ta$if1O3O4S6ji284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!zV$;!vm$!#>o%f0!wv&k!wc$!s;%Q1v!w6&lf0!#5{$m!sX&6lQ1Bf1!v=&n!sX+6n!sX&o!#?9%!{O-;f0!#4R%5FSEP!sv$pi2<7__arith!tr$<i2=7__sat48!s7$=i2>!s7&9!s7$>i2?!s7%50!s7$?i2@!s7&1!s7$@i2A4cstr!s4$Ai2B3HB!sR%Bi2C4dHa!s4%Ci2D4dHl!s4%DQ5mQ!#AW-5nO2S6!#AS&eQ!#K:$4lO2S6rg01ghS6s!#VP$6tO6Q!#B\14}Q1!#kz$2S6uQ4i!vD%5I!sw'!#Tv-[!#Tv&!#Ce$O4Q!#D'$\!#D'15O!$24,w!$W9/6vf1f@!#DC-!t`,5O!uD&w!#D6$6x!tY$qQ5O!wl%0124Q!#Cu$5sQ61f4!#=i-62Q64f6!#<z'67Q69Q6<f:O4S6y!s3$?Q6@Q6CQ6FQ6IQ6JQ6KQ6LQ6MQ!#56&Q!#51-Q6QQ!#4u%Q6S!|_9!}{W`Q!#3m'5OO2S6z!}mOz!}m&{!#3b3|!#3b`!sw%!#3II!#3;$z!#3;,Q6iQ6j!~E%!~9%!~0%!~$36k!ul$!xd-!}D$}!}v'~!sN'}Q!}l'6o!xs+!}a;1O2S7!|3%<!}K%!}@%!}5%!}&%!|z%!|s%!|k%!|c,!z+%6!z+'eQ6rQ!|@15O!|@&6v!|@&71!|@/!s_&!|@/\!|@+5OQ6v!|@+]!#ME2L!$7x&_Q3@f\O2!|P+f[!$<g,fZ!s3/Y!s3/X!s3-!$aE/!s:+3s6i!s725!s734!s733!s732!s731!s730!s712ra!~a/!$5W372!s3/3f2fC!~~91LQ3oQ5@!wA%4!#3'$75!#3'%1L!#3'95!#3'47!#3'4;O4S76!#3'Cp-0Q!#Fu+PQ6Og01hog01i[S77!#?X$jDS78Q1NQ3?O2Q!s<$Q!s7&=Q3>O1O2!s6'>O!ut$g01jmO2S79!s{%Q79!#4:&!v5%:!#BL,kYS7!|]$!s+%!#BX$3O2f2g01l7S7<!}k$O4f1Q!s2+S7=!#4yw!#4A$!#B>$!#iY%2S7>Q6_O3S7?!#?@/!#@iF7>!#4~+7@!#4~+S!tjU!tL&!tj%4O2S7A!t&&S7B!t$`!#BU%!#_#1!s%;JO1O1S7CO1S7DO!#^s3O1S7EO2!us$!to,F!uqaAQ6ag01lUS7GQ!#DZ/_O2S7H!$m_$!t8$I!#9'Ag01m8!s?7f5O6S7J!y7H!s+$7>Q6fO3Q6cO3!#FE6KO2S7KO3S7L!#9M,!s$%!#9S@i2E4__x!~]%Ei2F4__x3!s4$Fi2G4__p!#E#$G!}w0!#E0'1Q68O2!#E,'6lf!#Sw$7M!sG&2!sG$f3O2S7NQ1hQ7Ef!yi$OQ1hf5Q1]f3!vz$O2S7PQ5mf7!#4d&Bf5Q1`O2Q!#aD%f4!u`&Q!#:o/!s+512;!s+$E!s+$F!s+$Gf0!#5d+!x:%RQ1aO2p,2lo!#U`%D!#F<&p,4FPLOp,3GLOp,2LOO8!#;h\!#6i$6!#6i&!#;h5!#7H$4}Q73!#;h$!#E#/L!#;e3]!#E#+LQ73O4Q5[!#e?&`O2Q1g!#ey+1a!#iA$7S!s:-cQ1cO3S7TQ5!v&$UO2S7VQ5^O2!#ct&`Q54Q5i!t&%!sB$!s/$SQ7U!#Zs&a!sT%!sl$!s:'cO2Q5!$bJ$54!#dO%m\!w#&dQ1Pg01n_S7Wg01ocS7!#hJ8!s--!$v+$7WQ7XQ!#iF+bO2S7Y!sR7VQ7W!#8L&ZO3S7[eS7\Q7[g020gS7]Q!$v-%_!#?217Zf4f0f@Q5FO<Q1Y!sN&Q4ff_!w6'O3g0222S7^!$va&`!sA%f@O6Q!$vw'Q4f!s?'!sZ&3<S7_Q1Afa!$w&&!tL1f6f@O:Q1f!xP&a!#xI,!$wY%Q4ffb!xg,=!w8$=f0O2S7`!xG$=f0Q4ffc!tH,!$:S>!$278]!$27%PQ1:f!y,$a!s8/[O2Q2SO4Q!$m0:Q!$e}&7b!$%h,!sB%^O2S7c!tG:!sH$S!sd+d!$_C+!s@$]O2S7!$3l'!$k{&WO2S7f!sl,3I!se&g!$3W$!$kqGT!tC+h!$5#5!sR1P!sR+i!s8&XO2S7j!sN,4Z!sG&k!$5Z7!su1R!su+l!$5r+!s@$\O2S7m!s\9O!s\+n!s8&VO2S7o!sN-Y!sG&p!u~%O4S7q!$5q$!$2A'f1!$5qS!$?s:!s/'4]O1S7r!#=8-s!s/'!$|B9!sC%u!$5l%7uO2O3S7vQ!$5g:!sw$!sJ$w!$?w5!tJ$!sD$x!$5m%5W!$5m%5W!s?%yO4S7z!$5m%!v3&!$?75!uO+}O1S7{O1S7|O1S7}!u,+2S7~!vj'Q4ff1Q!$5{1aO1S80O2S81O1S82Q4k!$aj$83O3S84!$5v,85Q!$5v-7vO2S86!$5v2eO2Q86!$5v27v!$5v@!uc$O4O2S87!$5v-!s^$87O3dQ!$5q01!$5q57yO3S88O3S89Q3@Q!$5o$4GO2S8:Q84!$5jJ!s+/7pQ7o!#3c$7m!#3\17l!#3D3_O2S8;!sh1h!#3+'!#3^+^Q7jQ!}4%!~_D!#53'!~U37!$w\%fYO2Q7n!~%77d!}i+!#4G'7iQ7fQ!#4+&!$8%0e!$8%D85O2S8<Q!$7|$1!#;|%!#R?$!$jx5!$f,4!s/+!$i\&53Q!$^b18=Q3aQ3ZQ89Q2kf!$P:$!$8s0ZO2S8>O2S8?Q!$8c$89Q5\Q81!$8c%89!$8c/!|i$!$8c&5\!$8c-7y!$8c,!sN$!$8c+5WQ3a!#t/&WO2S8@!$8c+8<O1O;Q!$8^$!v$&8=f>!$8^$!$8Q2Q4}Q8=!}M%!#rS%Q!$8&$2Q82Q3[f@Q54Q!$7p$2!st'!v#&56Q3[O1S8Af?Q8?!$7n,Q57!sM%O2Q8>O3eS8BQ!$7i+Z!~d$8C!$7i0!t@$5:!sz&DO3O2Q!$7_$3!tG2!te$8BQ8C!$7_13Q82Q8D!$7_%Q5=!sZ'[O3O4Q!$7U&5BQ80Q3o!#cC%8DO2S8EO1S8Ff2!$-y+iQ8!tv$GQ!$/G,80Q8F!$/G081Q8FO2S8H!#vu$8I!wc&8!vt$!$/B&81Q5\O3S8JO1Q5PQ5QQ5R!sc%!t+&SQ5X!yb$NQ1^Q3xO1S8KO2!#Ch35YO5S8Lf3f2Q5[Q8J!#Ex+8H!xL+8KO2O3S8MQ!$+i+!s3$!$+i+81!#JC&Q5\!#^U$8!%;\,BQ5W!$+a&8OQ!$+\'5e!uC%f1O6Q!$+D$8OQ8NQ!$+?&!s]%!$+?%i!#FS$!$'p%81Q8HQ8LO4eO7Q5k!uw/8L!#]G'9!s>$D!s>'!$'f'!#fI65o!wo&P!wW,!$'N'8Q!#k;'!#ZH&8I!sN&5\!x#$!w|&R!#z,@!vx$!#{D65WO1S8SO2S8T!s>/8FO1S8UO2!#zba!v$$T!#{Oo80Q8S!#{OQ3aQ5WQ8@O<OBS8VQ8FQ8!#L@&8U!$%='!s=$!~P$W!#{o/S8Xf3O4Q8R!wI$!$%H&5\O2S8Y!$%HF63!v$&8VO<S8Zf5O4Q8YQ6=Q69Q6>Q!}y%[!}r'!}I$\!#kDq!#vLu!#7i$]O3S8^!#k]M8^!#k]$8_!#vL3!#j7D!#tb3!tS%`!#jD'8!$8:$S8a!#tb5Q6p!#U+\!}\/5nO2S8b!#sS183O2S8cQ6s!#C}%d!#UJ'6u!#6S$1h!}F$!#s949!#8P&!#s91:!#3V15OQ!#ry;6w!#3V%e!t6$Q!#rn38IQ8RQ8Xf4!{7/8YQ8Zf6!zS&yQ69Q8[Q!z@t!#q&f!z#J!yq&!#q&P!#p]-!yg'8a!#p]5Q!#pL^!wb&b!#pL'8cQ!y>-71!y>/!#p75:!y>+!#p70;!#9n2!#p70m!#p7-l!#ou-k!s3/j!s3/iO1Q!#n2/8ff2!z7874!z7&g!z7&!#mz2!z7+5!z757!z7%!#mj$!z7@!#bq/!#lX+Q!#kxD!#j?D!#i_D!#h8D!#gHCQ!#g'Q8]!#g',!#fjS!s+$E!s+$F!s+$!#fR07MQ7NQ7OQ!#e]55W!#e]&!#eS^7RQ5\!#eH~!#eH'!z7&b!#eH'!|d1!#eH-8!%+F$2!#76/!#eH4;!#76+LQ8fO4Q7\Q7[Q!#b,+=!}$2!#b,==!ss'O3Q!#b$+>!s<%!#b$4>!sU/_Q1Af?!#a{'!tB0!#a{2?!#Je,!#a{,@!uB,=Q!#aq0A!t9-!#aqR7m!#a_-fO2S8h!s8/l!#aqBb!#]m&8i!#US3oO2S8j!tG9!sH%d!sd+k!#aq1nO2S8!%K2'!#aq&hO2S8m!u5-c!se&n!#aqMe!tC+o!#aqCa!sR+p!s8&iO2S8q!sN,8;!sG&r!#aqEc!su+s!#aq1mO2S8t!s\9`!s\+u!s8&gO2S8v!u~-e!sG&w!#aq'8xp,1FQ!#^,+!#aqXFQ!#a;?8y!#a;%8y!#OW$z!#a;%7wQ!#`]'1^Q1IO1S8{!#`e%8{!sS%|O4S8}!#`e%!u#&!$oT4!#`M/8!#`M@cO1S90O2S91O1S92Q83O3S93!#`E,94!#`E/8zO2S95!#`E17~O2Q95!#`E28z!#`E@!uC$O4O2S96!#`E-!s^$96!#`EH8|O3S97O3S98Q3@Q8:Q93!#`:V8wQ8v!~+%8t!}}28s!}e4pO2S99!sh1o!}M+!~#,^Q8qQ!{U%!}$D!#3T'!|v38!#kQ&jO2Q8u!|J78k!|2+!~h+8pQ8mQ!~M'!#`:/7~!#`:D9!wa$:!#`:p!s8&[Q3gO!$1d09;Q3cQ3[Q98!#`E$3l!#`&%98!#Xy+{O2S9<Q9!#`7&98!#`7/!|;$!#`7&9<!#`7-8|!#`7,!sN$!#`7+8{Q3c!#S%&!t1$=!#`7+9:!#`749;!#`7>9;O!#`779!#`79!uq+8Af?Q3l!#`/1!sE$O2Q3kO3eS9>!#`/%8AO2S9?!#`&29!#:~%!#_z1!t2+!tP$9>Q9?!#_z39!#_z1!sZ'!#_z290Q!#_g291O2S9@!#_g-9!#_g49!#_g%9A!#Zi$9B!w;&9!#_g/91Q9<O3S9C!#_g-9!#_g/2P!ws'Q!#{m4!#__$9D!#__&9C!#__+9A!#~Y$9E!#_U,!s3$!#_U+9!#_U+9<!#Sf$9F!#_U-8{!#_U&9G!#_U/!u1$!#_U,9GQ9F!#_U'!s]%!#_U791Q9AQ9D!#_U'!ue-9D!#_U,9!#AG+9D!#_UB!w]%H!wE,!#_U'9I!#_U39B!sN'<!#_U,9J!#[:@9A!#_U98{O1S9KO2S9LQ!#_Ef91Q9L!#_Eo90Q9K!#_ERcQ8{Q9=O<OBS9M!#_E%!#_'29Nf3O4Q9J!vw$@!|4'<O2S9O!#_'I!uf%9MO<S9Pf5O4Q9O!#_'%!#WVv!#^pu!#6J$QO3S9R!#^pM9R!#^p$9S!#^pf!tS%T!#^p'9T!~0&U!#^pr!|w/5nO2S9V!#^p'!#N_06u!#5I$1h!|N$!#^]69!#^]9!~^1!#^]A!~^%W!t6$I!#^]39BQ9JQ9Nf4!zi/9OQ9Pf6!z,&!#^]~!#^]c!ylJ!y^&!#^]\!yT'9U!#^]r!wb&V!#^]<!y>-!#^]79!#^]9!#8v1!#^]0~!#^]-}!#^C-|!s3/{!s3/z!#^]29X!#^]<!z7%Y!z7&!#^]2!z7+5!z757!z7%!#^]~!#^]~!#^]~9Q!#^]~!#^]=8{!#^]i9<!#^]~!#^]'!z7&V!#^]E9X!#Hz%!#76-!#^]6!#76'LQ9X!#^]7!}$1!#^]?9!#^]79!#^]:9!#^];!tB0!#^]49!#^]89!#^]<9!#^][8t!#^K-wO2S9Z!s8/}O2S9[!%N]$9\!#^c;s!#Z_&9]!#S|2p+01AO2S9^!tP9!sg%u!sg+_!#^f0p+01@O2S9`!sY'!#^i&yO2S9a!uA-j!sh&bO4O4S9cO4S9d!#^oGv!tL+e!#Tw&S9f!#^r;r!sU+g!s8&zO2S9h!sN,99!sG&i!tZ%j!#^uAt!sx+k!#^u1~O2S9l!s\9q!s\+m!s8&xO2S9n!v2-l!sG&oO4S9p!#VQ,8!#^uL!#^~4!s+%8O1S9q!#^h'9r!#^{39s!#^{%9sO2O3S9tg024DS9u!%Z3+!$@w-9!$@w%!sA&5a!sA&5a!%Oy-i!%Oy&i!s{%vO4S9w!%Z1/!xf/!wC59k!xT$mO4Q9lQ9pO4S9xO4S9yO4S9z!%Z+<7|O1S9!%lN+2S9|!ve5!%Z+19tO2S9}!#_f18~O2Q9}!#_f29t!#_f@!u^$!#_f$~!#_f-!s^$9~O3dQ!%Z#R9oQ9n!~R%9l!~H%:0!~H,9k!~07BO2S:1!sn1e!}p+!~J,^Q9hQ9iO4S:2O4S:3O4S:!#_:B!#41%S:5!}D+:6!}D,9]!{T&{O2S:7Q9m!|s$:8!xV4_Q4Y!xV&!#3E&9gQ9aQ9bO4S:9!{v-!x7-2!%Z9-pB!%Z4$IQ4JQ1q!#cK+9vO3S::O3S:;!s?$qQ1:Q:!%ie,1p!%2@$:<O2S:=!sK:!%v8$qO2!{6%2Q:=g0250S:>Q1qQ2H!t8$Q3t!sv'O6!#Wc&!%hk%O1S:?Q:<Q1pg026:S:@Q1pO1O6O6!%\5-!{@&!zq7!#jO<!#jF,!~^0FQ7!~N2S:A!~_4:B!~_&:B!}b$:C!%u<2!%[B-!sg$!sM$!&EG,4]O1S:E!sL&:E!~h$9vO5S:F!%e];!#:I-!yE'!$om+2S:G!{8'9^Q9cO4S:HQ22Q!~`$:I!#kn9!~X0:J!~X7S:K!~[0:CO2S:L!~[29|O2Q:L!~[3:C!~[A!ug$!~[$:M!~[/!s^$:M!%t}4!#kC'wQ!zh%N!%to$!v%+Q!%tu@:!&95+!}k/!|x8!#6P'`Q:9O4S:!}x$P!%tx19|!#i:22!#i:3:KO2S:Q!%tx%1!#SS$Q3>!u+,:N!%[M6!$u@/O2O2S:RQ3mQ:N!si$!%DQ'!$q%$!}A&N!}A4w!}A,!sA,v!s9'3sQ1w!}L0!sA&6g026[!t2$>Q63O3!%tP&:!&$71!yu&!yV7!}=C!}C5!#=;65VO1S:S!}7%T!s,%U!}Q5V!s95W!}d'!$VT$:X!&#z52GO1S:Y!}l-V!}l'Z!#=N&!~2/U!#=i%7yO5S:[!}i0!}'%!y_0!#BT,9gQ:GQ!#Ay$Q2iQ9x!#86$\!$X+=FQ7{O1S:]O1S:!%i<'S:_O2S:`!}h9a!}h1XO2S:b!}h2:JO2Q:b!}h4X!}hB[!}h+c!}h0XO1Q:c!}h>oQ88O3S:d!}hRZ!&Cw7!#=g1!#5U'S:eQ:1Q!#=,$fQ22Q!}h4:J!}hFaO2S:g!}h,!#W_/p+01F!#Wb,p+01E!$~S-+01D!s62C!s62B!#Wn1Q3a!~m-df6Q!~J&d!}e$DQ!&fq-2EO1S:h!xx%iO1S:jO2S:k!#Pb%80!~m,d!~R-L!$BV$:lO2S:m!s?&:k!sS9!#3B$oO2S:n!$V9&:mQ3sQ1o!$V1,!s|'!#=[-:?Q:l!u,'BQ1K!sf&S:o!#nO%:oQ:lQ5g!sH$!sE$3O4O6O6g027cS:pQ1DQ:jQ1K!$Vz+:jO2O5!#43'g!#431!|S%!{y7!$%s?!#3v1!s82!#>b-!s;-2!&@I'S:q!#3v-!#JP3!s$3S:!#J`&:!#J`$:tg028kg029W!#?$6!#J_0!#4U/q!sA,11!%\q$:u!#=v/5!&#:'S:vQ2<Q:uQ:v!tF%wO4S:x!#4l%!v\&2~Q1:g02:IS:yg02:gQ19!zU+!#:'+3O1S:z!#?7512Q!&FI-S:{O2S:|!sP6!#4z-}O2S:~n010!s#$20000S;0!#KOC:tO2S;1!#502`O2Q;1!#503!#KOA!v&$O4O2S;2!#50/tO1Q;2O3dg02;TQ!#KN4!#3n$!#4L/!#IS0:GQ9mO4S;3!#8F$:OO4S;4O4S;5p,1Ff0!#Hy=5!w\%Q:z!#4n&`Q3:Q:u!s2$w!#3B$!s?+OO3!vf-101Q;0g02<^Q:zQ:_Q:{Q:}Q2L!xx$w!|h'{O2!s1'}O2O9O4Q5fQ2~!tC$0g02=l!vg&!y,$>GS;6!#3$$!#EZ-;7Q;7O2S;8!w0&S;9!s]&;8Q2@O3S;:!#`1$Q;:Q;9!s2%g02>dQ!s[$!#a=%g!s\'6!%Z\$!sb$Q2|Q1Nf2f1O3S;;!sn&!s;%1f0!sG%!s[%2f1!s[&!sL%S;<Q;;!sF,3!%H`'!tP+?F!t9%f0n20!v_'1!zH$00!#up$!%[|%!ts&;<pB1!s;$1124f0Q!ut$!#n\Z!#eU?]g02?fS;=!%@\+!#mOD!v7%0f0!u[$12;!tq$O1!#cU@O3i2H1H!s3$HO4Q;9e!xg'z!xA$eO4!|a'0Q:zO3g02@M!s6&2~g02@iS;>!#`B&!#TYCbQ9!$lJ%9`!#TY$;?!#=p,_!#=p,;@!#T\+CO2S;A!}&15!#T\'!#Tv+^Q!#SU%S;BO4S;C!$4mC!#V8%S;D!$4p4!#?O$9gO4S;E!$4l4!#_R%m!#V--9]!#V-';FO4S;GO4S;HO4S;I!#6q+f0Q:|Q!#5Y2!~s+!$:j,O!%1l$2!#;?+!#3I$Q:~!#3J4!#RcE!s52F!sA95NO1S;J!#8#,;KO!#:x2;!&:24;M!#;3%;MO2O3S;N!&IJ63O1!#:t+;!&9b%S;O!#HK5!tE$!&IG/;JO1S;P!#_$%;P!sb%QO5S;R!#ST5:e!#SB&2raO2S;S!#DZ$;TQ22Q!#7:$U!#^n<:]O1S;!#K/+2S;W!#7b6S;X!#:H/;NO2S;Y!#:H2~O2Q;Y!#:H2;N!#:H@!uO$!#:H$Z!#:H-!s^$;Z!#HR42!#HR+!#[4';QO3O3S;[!#H]&2raQ!#HY@;Of0Q;I!#Gs0!$<q33!#Gs3;XO2S;\!#Gs%2!#Gs5G!#Gs1F!#GS1!#H'F!#xc/;]Q5?!uJ%;[!&I46!%HH'!#Rb$mQ;[!#H6,5O1S;^O2S;_!#q]+5?!#Sm,;[!#G~/;PO2S;`O2S;a!s?&;_!sS8:n!zc%2Q;a!#Gs+;Q!#Gs'!sD$!#Gs0;`!#Gs/!sf%S;b!#Gs%;bQ;`!#Gs+;P!#Gs&Q!#Gn$;^Q1KQ5?!#=y%;^!#Gn-;\!#Gn0!{d&!{=7!#T{H!#Gq:!s/$3zO1S;!&\0%S;!&[~4;!&[~4;f!#3K&f!~;%g!#3K2!#ju'1^Q!sg$!sM$h!#3F6d!#3F%43O5S;i!#3$/!~b%!#8d4:5!#3:&3s0iO2S;j!#fB$;kQ2eQ;3O4S;l!#C_+mO4S;n!#_Y9!#3C0o!#3C8p!#3C0gO2S;q!#3C1;WO2Q;q!#3C3g!#3CAi!#3C'r!#3C/gO1Q;r!#3C?4:O3S;s!#38&3s0i!#39Bh!#Tl1;@Q;SQ;CO4S;tQ22Q;H!#TM1;W!#3XEpO2S;u!#3X-;]Q4>!tb&;s!~Q;!%T+$!~R+s!~R-6O1S;vO2S;w!~3&!&Tc,;s!~M04!}6$xO2S;y!~M'w!sS8:n!&U8&;y!~M,!&U0%!sq'!~M3x!~M0!sf%S;z!~M'zQ;x!~M,42!~M3v!s=$!&Ut&;v!~M0u!~M2!zf%!zG7!#>|K!~M=!'1r,;!&a;4;!&a;4;!&a;&;!&a;$;!&a;3!%8s-;!&a3&<0!~J7!&a3'JO5S<1!#>L8;S!#CJ3!~J'1iO2S<2Q2\O4S<3Q9^Q:2O4S<4O4S<5!z|$mO4S<6!#`N=!v/+!uc$S<7O1S<8O1S<!'4{+2S<:!~g8<;!~g1~O2S<<!~g3oO2Q<<!~g4!&aAA!v/$!~g$<=!~g0~O1Q<=!#?+@;O3S<>!~g,1!~gC<0!~g+!~V%!#6e4;DQ!#6W&<?Q2eQ;EO4S<@Q2iQ;GO4S<A!#312o!#31D<;O2S<B!#3113j!u+&<>!#31<1!#31,<>!#31+3wO1S<CO2S<D!#>]&p!~\+<>!#31/2IO2S<EO2S<!y9'<D!sS8:n!&m>&<F!#31+2J!#31'!&m&$!#31/<E!#31/!sf%S<G!#31%<GQ<E!#31+2I!#311<CQ1K!&mk+<C!#31-<B!#310!{M&!zi7!#>XE!~z/!#313!#lC$O1S<H!~q4<I!s95J!#3+%<J!~]%K!#Ju5:h!#Ju-!sl$!sR$L!#315!tE$!#Ju/:SO1S<!#L,$HQ<!#L,$<NO5S<O!#3O/!~f%!{$&l!$/<@!%gF%2!$^_+mO4S<P!#si'<QO4S<RO4S<S!#>~9!#3=0T!#3=8U!#3=/<KO2S<V!#3=1<:O2Q<V!#3=2<K!#3=AO!#3='W!#3=-!s^$<W!#KCH<NO3O3S<X!#3H+2!#3HCL!#?17!#7u/5Q!#7U'YQ:1Q;BO4S<ZO4S<[Q22Q!#3H3<:!#3HEUO2S<\!#3H2f!u+&<X!#3H<2!#3H-X!#?S,7O1S<]O2S<^!#3H&o!&zZ$!~x+X!#3M/<MO2S<_O2S<`!#3M&^!sS8:n!zm%2Q<`!#3M+<N!#3M'!sD$!#3M1_!#3M/!sf%S<a!#3M&aQ<_!#3M+<M!#3M2]Q1KQ3f!#3M&]!#3M/!#K#1!{@&!zy7!#?XE!#3M?!s%%:i!#31-!'$O4<!'$O4<d!#3W&d!~G%e!#WN6FQ2EO1!#3\/c!#3\&f!#3\6b!#3\3iO1S<g!#3\&g!sb%hO5S<i!$+%;!#uA-!#3V43!#3V'!#^h%S<jO4S<kQ;SQ!#@8$l!{a$RO4S<m!#X%<!#?{$n!v4+2S<!#Kd8<!#Kd0<eO2S<!#Kd2<TO2Q<!#Kd3<e!#3dA!#Kd'<!#Kd/!s^$<r!#3dIh!#3d$!#Ko,3!#3dCf!#3d'!#31$!s2&@!#7x+<PQ9^Q;FO4S<tO4S<u!#3S2T!#3SEpO2S<v!#3S2e!ts&<!#L$=3!#3S-!#L$,5VO1S<wO2S<x!#3S,e!#3S-!#L,0<gO2S<yO2S<!#q{&<x!sS8:n!zd%2Q<z!#3S,h!#3S+g!#3S4y!#3S0!sf$S<{!#3S&{Q<y!#3S,g!#3S2wQ1KQ3e!#3S&w!#3S/v!#3S1!{7%<o!#WTZF!#3S>9qO1S<!#Kl%S<}!#3>4~!s94=!~_%5Q=0!~<$=1!#3Q55U!#3L/~!#3L%=2!#3L6}!#3L0b!#3D%1b!sZ%3O5S=!'-:0!~P%!#;r/k!$I2:p!&$d$!$G^%=5!#t[&O4S=6Q2iQ<QO4S=7O4S=8!#?z:!#3<-=9!#3<7=:!#3</=!sQ$;!#3<2oO2Q=;!#3<2=1!#3<@=!'-T'=<!#3<-!s^$=<!#3<H=!#ap$==!#3<+4!#3<B=2!$,s7!#o%$<jO4S=>Q;SQ<ZO4S=?Q22Q!#3<4!#L3E=:O2S=@!#3<2d!ts&==!#3<<4!#3<,==!#3<+3xO1S=AO2S=B!#3<,d!#3<,==!#3</1bO2S=CO2S=D!s?&=B!sS8:n!z\%2Q=D!#3<+=!#XC+!sD$!#3<0=C!#3</!sf%S=E!#3<%=EQ=C!#3<+1b!#3<1=AQ1KQ!'Rz%NQ=A!#3<-=@!#3<0!{/&!zh7!#XCH!#3<97C!~a%F!~t5!'F&3S=H!#3/&H!~#%I!#3/2!$Cj'1^Q!sg$!sM$J!#3&5!t@$2O3Q8|O5S=K!#?25!#>O$!s2&3Q!$V{2!~l-5!~l,L!#tk&!~n%MQ22Q!~i%N!#XA=FQ<7O1S=OO1S=PO!~y-Q!~y9R!~y1IO2S=S!~y2=9O2Q=S!~y4I!~yB!'XL'=T!~y0IO1Q=T!~y@97O3S=U!~n,5!~nDJ!~n+!~L%!wH0?!#7&+!#6f%g!vv%VQ2iQ<tO4S=W!~|2=9!~|FRO2S=X!~|3c!u%&=U!~|=5!~|/U!~|,1IO1S=YO2S=Z!~]&9!$8c+=U!~w08{O2S=[O2S=\!~w'Z!sS8:n!%-Z&=\!~w,!%-R%!sq'!~w3[!~w0!sf%S=]!~w']Q=[!~w,8{!~w3Y!~w$!%/>&=Y!~w0X!~w2!{=%!zf7!#X1H!~w:!#oX$S=^!~d5!'+z3S=!'+j&=!''h$=a!$EK66!#?$-=!'+m%S=b!~|7!'+p08K!#?$%!%eH%=cO5S=d!#3:/!~I%!s2&6!#G&0`!#3@;6!#3@+e!$VS&O4S=f!s,%g!#>}9!#3&0h!#3&8i!#3&0aO2S=j!#3&2QO2Q=j!#3&3!',0A=!',0'=k!#3&/aO1Q=k!#>}I!','$=l!#35+6!#35Cb!#>}1!#>l$!w1&Y!$-F+=L!$-F&!vh%mQ22Q!#324Q!#32EiO2S=n!#322b!t~&=l!#32<6!#32-l!#32,8O1S=oO2S=p!#?0,b!#?0-l!#370KO2S=qO2S=!',M&=p!sS8:n!zd%2Q=r!#?0,c!#37+K!#374q!#370!sf$S=s!#37&sQ=q!#37,K!#372oQ1KQ3b!#37&o!#37/n!#371!{:%!zs7!#379F!#3702!s%7FQ!&@W$S=!%Go3S=u!s95v!#37&!$By$=wQ!$gv-!~i0u!~i-!sA2t!#K-0_!#K-&_!s{%xO4S=y!#3+?!$0#%spO2S=zQ!~V%!#Vp<=O!u=-2S={!~X7!~U1wO2S=|!~U3hO2Q=|!~U4w!~UBy!~U+}!~U0wO1Q=}O!$g`=!}7%!s2&VQ4Y!#5u,!#B7&=e!#As+S=~!v%+!u]-!$7>-!$e-1!#3`-xO3O3S>0!vy$!|3&>!'N:'DO2S>1!sB9!{m%iO2S>2O2S>3Q>1!sK37RO2S>4Q>3!se6:n!&BT%Q>4Q:>!}6'x!#I@+_!}647R!#I@0!&C<$>5!}6&>5Q7R!#I@,_!}6+!sk/>2Q1DQ:@Q1D!$f6$g02AjS>6!yv%1O6O5!'P3$g02C8p,2rag02D@Q!$\x$2S>7O2S>8Q1!'Qd%g02DhS>9Q19f0g02EMS>:Q19g02F2S>;O2S><O3g02FWS>=!$2=&!$;v&!'Qr/^!&NH&>>!t-+Q!t%$Q>8Q!s}$f0!|[$!so9N!$F{&!$9;$>?Q!$BP%!sl'!t6$f0O2!ss%Q>>O2S>@!sw1i2I1z!s|$I!tm%!$7''!sq-f0Q!s^3!uH0!s>+!s^+f0!sS62x!sS0O2!t+%!t@%>@!vV$G]!sD'!'T=&>?O2Q!wz$!s='BQ>?!zP$Q:@Q>?!s;$!uo4!sM&>7!z8%!u52e!w64!sG4>;g02HhO6!#;`$!tt%::O3S>AQ3s!s6%!$c9%!tO2>AQ><O3S>B!v90!'U05!~c2=zQ!~D%S>C!~G<!#8c3!#8f-FQ<!$%H4>D!#8'%>DO2O3S>Eg02In!#D8&i!#[o,|!#8&/1!$AP2!zq%!$mB$3S>!$mB&!t|&!uc+!#4L6!#7'/>EO2S>G!#7'2{O2Q>G!#7'2>E!#7'@>!$l0'>H!#7'-!s^$>HO!$weViQ9!%VB%9^!%Wj'<jO4!#s62;D!#s6&Q!$J''=L!#:f$f|O2S>I!#Nb%!$ImD!$KL$S>J!$$S&!#OS3]!sm$=z!s<&<P!#Cf,e!#Cf-!#8w$!$U',4!#8v5!z^/f0O5g02JZ!%RH&!%/|$!$A[1H!$A[1G!$A;1!$AkF!$A[/>Kf4f8!$Qi?!$Ql4!&_;-2O2!&_&-!%AcC!$RD@Q6aQ!&Z+$7>Q!&Yy,!%9u+!sfE!%9['7K!sf+!%9HH!ue'hf0Q1]f1!#;~&1hf1!&X0$1KO!%Aj1!%8q$f0Q1D!%8]&LOO3!$SiA8!%51$!xW+!#H@&4}Q>!$Ml$2O4!$VGxQ;=!vA'L!w%0!$VMJ!t|$Bf0!v'$!#E1%!$V]'1D!$V]B!sm%Q1DQ74O3!#<9%7!$YI$!v2$6!v2$f0O4!#;^$f1Q1Df0O6!sF&5!vR&DO4g02KdQ1AQ3Pg02LjS>LQ!#3n$!s/~!s/A=!s%$gQ2|Q3Pf?Q2MQ1n!~B$p,2sp!+L:,>f=f<p,3s0ip!$6=%q!+Iy$f8f7f6f5p,3s2!sC$3!s+$4!s+$5!s+$6i!+Jj>4f3f2f1!+Jj%!#8f40!#TE,>MO3Q1g!%=o+f0!s7&!+P''!s7'XQ1Af0O!&\d$!wS$0!wS,!s;$@!s;'FpQ9;!s;&!s>+!%IQ'!s6'!%Oy%O2Q2|p,2Stp,2s!s'%O3S>NO2!s$,S>OO2i2J2m'!y/$JO2i2K2t!$_z$KO2i2L2t!'?7$LO2i2M2t!yY%MO2i2N2t!#A?$NO2i2O2a7!s4$!sz$P2a!sl%PO2i2Q2a!sl%QO2i2R2a!sl%RO2i2S2a!sl%SO2i2T2a!#7r$TO2i2U2a!&dp$UO2i2V2t!sB%VO2i2W2t!sB%WO2i2X2t!$b-$XO2i2Y3ms!uI%Y!#;`EgQ>!&XH$Q;A!#;`?!#:v+!#<8$S>P!#;q'2!$_'&EO2S>Q!#;~+9lQ9!&MfH:7!s|&R!#;t;_!#;t3!tF+DO2S>S!#<%+9[!#<K%!#Mz'!zs56!zs/Tg02MDS>UQ!~O~!~OT!x-E!v^,1!v^&V!v4,LO2S>W!$8i%!s;'RO2S>X!xYI!s[+JO2S>!&[`%>Z!xf5TO!#Fu'L!s<,NO2S>!+MK,>S!sh&\O!%|WKp+01KO2S>!&b=%!y3:!t2,!+@c%>^!yD=SO2S>!+N/&=e!s?,MO2S>!#cS'O!{y$!ss$a!ybBE!#G?,>MO3Q>O!#Bu%J!s-&K!s-&L!s-&M!s-&N!s-&!sV'P!s-&Q!s-&R!s-&SO!~y+!~s'!~m'!~g'!~a%S>b!}@$Q!{2~!{2A!{%[9^!w4&cQ>]!zt2QO2S>d!ztRIO2S>!&$c%>f!zt+!xi,LQ>`Q!xK'!zL9>Z!z1;!{+%!yx0>X!sH'eQ>WQ>V!yMBD!#Mf-!#=p:!zp$!#=s~!#=sL!{?~!{?=p+01D!{4~!{49!{'\`!z-&gQ!#6/%!zN,PO2S>h!{'RHO2S>i!s{&j!{',X!{'-!z%,!{':f!{'<a!{'5d!{'-]Q>c!{'BC!{'KR!~#$!{-~!{-~!{-^p+01C!z~~!z~0!zu\!%Wk%>kQ!#60%!z@,OO2S>l!zuRGO2S>!&=n$S>n!zu,d!zu-!ys,!zu:j!zu<V!zu5h!zu-YQ>g!zuBB!zuKQ!}q$!v#$!zx~!zx~!zxT!%>4+!zt~!zk_[!yn&oQ!#5p%Q>[!z^RFO2S>!+3R$S>q!z^,h!z^-!y\,!z^:n!z^<c!z^5l!z^-eQ>k!z^BA!z^K!zY&+01N!z^2!x6+!ze~!ze~!ze;!z]~!zT_!#SN%S>rQ!#5O%Q>`!zT@>^!z6,l!z6-!y4,!z6:q!z6<g!z65[!z6-iQ>o!z6B@!z6K!z1&+01M!z6;!z?,!z=~!z=~!z=0f~!z-p!y}R>RQ!#4]%Q>W!ylA\!yl,[!yl-!xj,!yl:^!yl<k!yl5`!yl-mQ>r!ylB?!ylK!yg&+01L!ylDp+01H!yo~!yo~012Rf}!ygg!y^SP!#Xq&Q>]!y^Aa!y^,`!y^-!x\,!y^:\!y^<o!y^5W!y^-pQ>R!y^B>!y^K!yY&+01K!y^HGp+01F!ya~!yaxf|!yY^!yPSJ!#`O&Q>Y!yPAV!yP,W!yP-!xN,!yP:a!yP<r!yP5]!yP-QQ>P!yPB=!yPK!yK&+01J!yPHFp+01Ep+01D!yS~!ySnf{!yKU!yBR;D!#dj&Q>e!yBAc!yB,]!yB-!x@,!yB:V!yB<R!yB5Y!yB-SQ>J!yBB<!yBK!y=&+01I!yBH!y=%p+01Cp+01B!yE~!yEdfz!y=L!y4R:5!#nm&Q>i!y4Ag!y4,Y!y4-!x2,!y4:c!y4<P!y45!sH+eQ;AQ;D!y4B;!y4K!y/&+01H!y4H!y/-p+01Ap+01@!y7~!y7Zfu!y/C!x~R9e!#lj&Q>m!x~Ak!x~,!w|+L!w|/!x~:g!x~<J!x~5i!x~,:1Q:5!x~B:!x~K!xy&+01G!x~H!xy3f~!x{]y!x{rft!xs:!xjS_!#jQ&Q>p!xjAo!xj,!wh+L!wh/!xj:k!xj;!yJ%!xj1!$Bi'!zR$9e!xjB9!xjK!xe&+01F!xjH!xe0f}!xg]xfw!xghfs!x_1!xVSk!#h2&Q>Q!xVAr!xV,!wT+L!wT/!xV:o!xV;!y6%!xV1p!xV-`!$,2%!xV>8!xVK!xQ&+01E!xVH!xQ,f|!xS]wfvfu!xS^fr!xK$!xBS]!#ea&Q>S!xBAR!xB,p!xB-!w@,!xB:r!$2+;e!xB5Q!xB-!$3?+!xB<7!xBK!#IX,!xBH!x=&f{!x?]vfuftfs!x?Tf6Q5[!x-&>T!uMA!#Ec-!#`OC!uH&fz!uJ]!uH$fr!uJ<!$6O,O3S>sQ!$>D/6O3S>tQ!$>G/!s:$uQ!$>J'6O2S>vQ!$>M'6!$>M+S>wQ!$>8'6!$>P+S>xQ!$>S-6!$>S&S>y!s9+!$>V%S>zO2S>{Q>NO2S>|O2S>}O2S>~O2S?0O2S?1O2Q2x!wD%O2Q>seQ5[Q>tQ?1f9!s1$uQ?0f8!s1$vQ>~fD!s1$wQ>}f0!s1$xQ>|fC!s1${Q>N!s/$yQ>zf<f=O4Q2x!$@$+O2!{I'!s$G!#=>%>bO2eO4Q;>Q1Ag02M^!y78!y$-!xa\p,1F!xM$!&r|%!,q5&1!,pX/!,pl$!,p^9Q1p!$L7%!zQ+1m!us$Q!,ks&RQ>TO3ei2Z2STpB212Z!s+$Hi2[2FR!s2$[OBi2\3sfE!s5$\OB!s$3Q:zf0O6!s`%!s;'i2]4Heqm!s<$]i2^2m!&hb$^!t6%i2_2WM!s2$_i2`2MU!s2$`i2a3dWD!s3$a!tO%i2b3GO!tn%bi2c5GUAR!sH%ci2d3dS!&_N$di2e9diet_hull!s9$ei2f3dHd!s3$fi2g3dH!s@%gi2h3dH!t1%hi2i2C!%{p$ii2j2MI!s2$ji2k2H!&`Z$kO!s-%]i2l2m!$M2$!sq%!vR%_!s+$`!s+$!u/&!s+$b!s+$c!s+$!tV%e!s+$!+IZ$g!s+$!+GQ$i!s+$!$Nx$!t<+!s+$!vR&!s+$!t6t!t8&!xG$Q!%~+-!,qw$!,ql5qQ!,qH<U!,p&N2!$YM+!,A',!zP$m4SPH!wL%!+`6$Z!s+$_!s+$`!s+$j!s+$c!s+$bi2n2FC!s2$!+cx$[i2o3x3!$H{$oi2p3x3!$Hz$pi2q3x29!s3$qi2r3x28!s3$ri2s3x2!#8`$si2t3x2!sZ%ti2u3x1!sZ%ui2v3x1!sZ%vi2w3x1!$KK$wi2x3x1!$KJ$xi2y3x1!$KI$yi2z3x1!$KH$zi2{3x1!$KG${i2|3x1!tC%|i2}3x1!u+%}i2~3x1!tP%~i302x!t5$30i312x!t4$31i322x!t3$32i332!+Ou$33i342w!t>$34i352w!t=$35i362w!t<$36i372w!sV%7i382j!t:$3!uP%lo").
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
              F (Z_to_bv 64 (addr! (AddrU.f___stdio_write + 0x120))) fc None m1 (seg_rom psegs)).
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
        sysret_fast (addr! (AddrU.f___stdio_write + 0x118))%Z;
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
                F (Z_to_bv 64 AddrU.f___stdio_write) fc None m (seg_rom psegs)).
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
        sysret_fast (addr! (AddrU.f___stdio_write + 0x90))%Z;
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
                F (Z_to_bv 64 AddrU.f___stdio_write) fc None m (seg_rom psegs)).
  Proof.
    intros until canary. intros FC BUFB SRC -> -> -> FD ST LO GLO SSP MI Fp0 FPLO FSEP1 FSEP2 B0 BS0 BUFLE BShi S0 Shi SP47 B47 S47 SEPS SEPB.
    eapply stdio_write_body; eassumption.
  Qed.
End StdioWrite.
