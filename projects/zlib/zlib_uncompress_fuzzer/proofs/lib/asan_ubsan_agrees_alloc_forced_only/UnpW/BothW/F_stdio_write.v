(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import Stdio_pure.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.BothW Require Import BImg F_syscalls StdioFiles Stdio_kit MonadF.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.LibA Require Import SysStepF.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_stdio_write () := KReplay.lz_vm "#$egI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00!sH<4list00C99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib4Step8rw_cellsC:!t7x4UnpW5BothW4BImg5bsegsC56Stdlib6ZArith6BinInt1Z3addC!x-@;bv_unsigned!x5>Z03!whG1C=!um~!um$=F_stdio_write7CANSEC1:StdioWrite4Body5frame!wK~!wK&!tF%Files:file!xk&!y|y4Spec6Prelim7zlengthI!wz?0!uw~!uw'F_syscalls7got_sspK!}:A2I!}:}5Cells4cell00K!t6~!t6-1!|oA7Z_to_bv!wQ~!wQ59ssp_guard!wSB1!#5g}3Mem7mem_inv!t5~5Frame5munch!#8M<prod!#:G-!sF81!#6G<sub!#5u?2!uX~!uX&wmono!t5~!t5%3stk!{8AD!#9%,_in_range!w@25Logic3and00!vs<2le!vr@!wU=2lt!trA:bv_modulus!t1,5Lists7ListDef6Forall02!yK<3na!#>q|4LibA5ExecF6acc_inK!tV@2!sEA1!tu~A5StepF=rng_acc_litZ'K!x_72eq01!};=bool!};?!sF$!xd=>pow_pos_nonneg!}c=pow!zN84True!zO>:pow!t'&I4!sJ&9micromega:ZM!s1';!s_%!w,$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'0C!su;5eKind!wa=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr02!stD3Op203!spE!sIF1K!v=A1!v|<8B!uJ&C!yM@CZ!sT$Checker_sou!wY4!|V,0!srA=!sr0C!y{<4find!#5ZB!}j-!sG90!#3e~!#3e$<sf_evtF_step!#;,~!#;,$mkR!x]<!#P]&!#=kz6Common8PropExec7seg_romK!#SqC!#ECAD!#EC%_obligation_1K4ELinuxProcessSemantics5Riscv5Instr5instr06!sRHmsize04!wj~6MState2MS!t_A7Prelude4tree02!sSO1!xlD1C!su:?!s<2>!t,$!sE+:fetch_wo!#HL>bool02!t0Z8is_ecallI!xIM0C!v;ADecodeC:d!s-$_any!xN~8!~P$ast?sf_install_loa!#WSA6bv_addC!xUIsex!#DTEextract!#E_=N!xxM6BvBase@le_bytes_to!xv&!xVX>machine_result01!x^A3Sem4core00K!sOJ1!vjI9bvmap_setI!u@Y=!u@'state!#_n~!yr1load8_direct!#Uf~!#Uf,2!t6~!t6/5!vb~!vb+=sf_addr_ztobv!#G_;6of_natC!#@Z68eq_trans!#<;~!#<;,9b_add!~[$!v?}4StepD!#Rd'!#<e&add!w\~!w\+6!w\$2!t9~!t9+7sf_refl!#D-~!#D-$Aeff_fp!}i$_intro!#4sD3eff!#RY~!#RY&;sf_acc_convK!#Ph<1!{g<ind_r!{g~!{g/5!zF~!zF$!{c$F!{c7_rC!wzD5alu64!#E?Galuop!xN|!#HT3alu_add!#GVM:!}9~!}9+8sf_congT!tgN7!#E0Y<write_to_mem!uS~3Mem2wa!t0~3Mem3le8!wh~!wh+@!#FD,store!#D^Q=!|Q$!#Dc&!u$~!u$0!tx$!#AS&!#6B~!#6B$B!#8-%!tE$!#8/$!#4R~Step>!#||&_boun!#5i~!#Bw$:!t;%size!#?b~StepD!#pg%!vm&c!yP~!yP$!tC$A!vn+!tD%ok!vq~!vq%5c!vl~!t5,7cell_at!t7~!t7%6!wp~!wp-!{`,writ!v^~!v^&8!v^$up!|r~b3TacA!z7%lb_of!~3&!#Ze;!$%W$!t_~!t_-u!t_-!t?~Tac5dfact!t3~3Tac?!#3\%tx!#HX%!t=~Tac4ib!#mt$!#Gd53and!#H#97f_equal!sC86eq_sym!#Qi;9add_assoc!ww~!ww$ib!#6#~!t3%9!ww+!t7~3Tac@!#3_'frame_h!#n~8or!#ve44Znat5Nat2Z9i!#wk&!#sXE8!sJF6!um~3Mem:!#3S$_le!t\7!#xh:!#tlD5Psatz06!sOK2!tLN1!#z6?3!sD@!#wAE4!w]F3!zL~3Tac6wds_okI!}x~Tac5wdesc!$8_~!t5/1!vR~3Tac>munch!#>V$_w!#G;~!#vh$;wmono!#?n~!uQ+;stk!uO&h!#S3M!#P2z!#V_28!#V_%i!#:3;7add_0_r!#:p75proj!$9Y=leb!#ew<leb_l!wF~!#b{24!t9~!t92!#{#N5!sRG;branch_cond02!#E7;4negb!#pNH6bv_eqb!v2~!v2+!#[t&1!t;~!t;+<sf_!vK&pc!zs=2!zs=eqb!$-:'4Bool!s'$>negb_false_iff!{==eqb_eq!$2CH1!#DV;i!#I+{!$=<,4evtF!w[~4Step@!#ec&lit_self!#51~!#51,6v!#5/$!#|]?9bv_!#gZ$!#}}En!sKFnot!#h>D2w!{q~!$-$&6ret_pc!t7~!t7&;!t7%_fold!uM~!uM'w1_lit!#6_M4!#?6~!#?6$stk_release!}l~!}l&9evtF_don!$Kh82ex!$Eg3!s@,1C<!tny!$]eM@!sE-_post".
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
Definition STDIO_WRITE : Z := 0xc31b4.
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
               F (ret_pc ra) fc None m' (seg_rom bsegs)
      /\ munch [(bv_unsigned sp - STDIO_WRITE_DEPTH, bv_unsigned sp); (Fp + 32, Fp + 64)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ stk bsegs m' lo (bv_unsigned sp)
      /\ rw_cells bsegs m' Fp (file_cells flags (B + bufsize) B B wfn B bufsize fd mode lbf tail)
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
    Hypothesis FC0 : rw_cells bsegs m Fp (file_cells flags wend (B + zlength buf) B wfn B bufsize fd mode lbf tail).
    Hypothesis ST0 : stk bsegs m lo (bv_unsigned sp).
    Hypothesis SSP0 : ssp_cells m canary.
    Hypothesis MI0 : mem_inv bsegs m.
    Hypothesis BUFB : bytes_at bsegs m B (to_bytes buf).
    Hypothesis SRC : bytes_at bsegs m S (to_bytes s).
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
      bytes_at bsegs m p (to_bytes l)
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
      bytes_at bsegs m1 p (to_bytes l).
    Proof.
      intros m1 p l (BA & _ & SEP & _) MU. pose proof (bytes_at_bound _ _ _ _ BA) as BB. rewrite length_to_bytes in BB.
      destruct SEP as [-> | [S1 S2]].
      - apply bytes_at_nil. cbn in BB. lia.
      - apply (bytes_at_transport _ _ _ m1 _ _ BA MU). cbn [disjoint_from]. rewrite length_to_bytes.
        unfold zlength, STDIO_WRITE_DEPTH in *. lia.
    Qed.

    Lemma data_ok_skipn : forall p l k, data_ok p l -> 0 <= k <= zlength l -> data_ok (p + k) (skipn (Z.to_nat k) l).
    Proof.
      intros p l k (BA & T47 & SEP & RR) Hk. pose proof (bytes_at_bound _ _ _ _ BA) as BB. rewrite length_to_bytes in BB.
      split; [| split; [rewrite zlength_skipn; unfold zlength in *; lia| split]].
      - rewrite to_bytes_skipn. replace (p + k) with (p + Z.of_nat (Z.to_nat k)) by lia.
        rewrite <- (firstn_skipn (Z.to_nat k) (to_bytes l)) in BA. apply bytes_at_app in BA as [_ BA].
        rewrite length_firstn, length_to_bytes in BA.
        replace (Nat.min (Z.to_nat k) (length l)) with (Z.to_nat k) in BA by (unfold zlength in Hk; lia).
        exact BA.
      - destruct (Z.eq_dec k (zlength l)) as [->|NE].
        + left. apply skipn_all2. unfold zlength. lia.
        + destruct SEP as [-> | [S1 S2]]. { exfalso. unfold zlength in *. cbn in *. lia. }
          right. rewrite zlength_skipn. unfold zlength in *. split; lia.
      - rewrite zlength_skipn. eapply rng_sub; [exact RR| lia| unfold zlength in *; lia].
    Qed.

    (* [comment removed for export] *)
    Lemma data_ok_skipn_w : forall p l k, data_ok p l -> 0 <= k <= zlength l -> p + k < 2^64 ->
      data_ok (bv_unsigned (Z_to_bv 64 (p + k))) (skipn (Z.to_nat k) l).
    Proof.
      intros p l k D Hk LT. pose proof (bytes_at_bound _ _ _ _ (proj1 D)) as BB.
      rewrite unsigned_lit by lia. apply data_ok_skipn; assumption.
    Qed.

    (* [comment removed for export] *)
    Lemma frame_iov2 : forall m1 j0 w1 w2 w3 w4, rw_cells bsegs m1 q (frame j0 w1 w2 w3 w4) ->
      bytes_at bsegs m1 (bv_unsigned sp + -104) (iovec_bytes [(w1, w2); (w3, w4)]).
    Proof.
      intros m1 j0 w1 w2 w3 w4 FR.
      change (frame j0 w1 w2 w3 w4) with ([CB 8 j0] ++ [C8 w1; C8 w2; C8 w3; C8 w4] ++ [C8 canary; C8 s6i; C8 s5i; C8 s4i; C8 s3i; C8 s2i; C8 s1i; C8 s0i; C8 ra]) in FR.
      apply rw_cells_app in FR as [_ FR]. apply rw_cells_app in FR as [FR _].
      cbn [cells_size csize Nat.add] in FR. replace (q + Z.of_nat 8) with (bv_unsigned sp + -104) in FR by lia.
      eapply bytes_at_ext; [exact (rw_cells_bytes_at _ _ _ _ FR)|]. cbn [cells_bytes cbytes iovec_bytes flat_map fst snd].
      rewrite !app_nil_r, <- ?app_assoc. reflexivity.
    Qed.
    Lemma frame_iov1 : forall m1 j0 w1 w2 w3 w4, rw_cells bsegs m1 q (frame j0 w1 w2 w3 w4) ->
      bytes_at bsegs m1 (bv_unsigned sp + -88) (iovec_bytes [(w3, w4)]).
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
      rw_cells bsegs m1 q (frame j0 w1 w2 w3 w4) ->
      rw_cells bsegs m1 Fp (file_cells flags wend (B + zlength buf) B wfn B bufsize fd mode lbf tail) ->
      rw_cells bsegs m1 got_ssp [C8 (Z_to_bv 64 ssp_guard)] -> rw_cells bsegs m1 ssp_guard [C8 canary] ->
      mem_inv bsegs m1 ->
      munch [(bv_unsigned sp - 112, bv_unsigned sp); (Fp + 32, Fp + 64)] m m1 -> wmono bsegs m m1 ->
      stk bsegs m1 lo q ->
      evtF bsegs RNG (POST tt st)
          (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -112)) gp tp x5 x6 x7 (Z_to_bv 64 (zlength s)) (Z_to_bv 64 Fp)
                   x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (Z_to_bv 64 ssp_guard) x22 s7 s8 s9 s10 s11 x28 x29 x30 x31)
              F (Z_to_bv 64 0xc3248) fc None m1 (seg_rom bsegs)).
    Proof.
      ltac2:(KReplay.run1z (kr_t_F_stdio_write ()) [] "#/C{p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q10Q11Q15!s\%<O1pB1!t=$=g002]S1>Q1<O1S1?Q1:!s%hg003=S1@g004fS1AfIg006SS1Bg0070S1CQ19p,2spO2S1Dg007ZS1E!ua288S1FQ1FQ!ug'GO1S1H!s2%IO1S1JO1S1KO2S1Lg008]fHfGfFfEfDO5O4Q1@Q1AfJp,2Fpg00:kp,5flagsp,4wendQ1Bp,!tb$<cS1Mg00>NS1Np,3bufO2O2S1Op,1Bp,3wfn!s0%7bufsizep,2fdp,4modep,3lbfp,4tailO;!tH+Kg00>lg00@aS1Pg00AAS1Qg00BiS1Rg00DQS1SQ19g00E7S1TO2S1UO1g00FnS1VQ1QO1O3!sv+LQ1TQ1PQ1QQ1Rp,6canaryO1Q!sQ+S1WO4g00GNS1XQ1AfMO2g00I5S1YQ!tQ$J\S1ZQ1NQ1NO2S1[g00K<S1\!s9%g00K\S1]Q!w[$L9S1^Q!w+%_O2Q1DO4!tN$[Q!sW'!va$2FpQ1^Q!z@%`O2S1a!s>0!zS$bO2S1cO4!t{$[!uN$3S1dp,1mfNO3g00LWS1eQ1A!s9$O!s9$N>S1fQ1AfPp,2loQ1L!uU$Oc!yV,g00PVS1gg00Q1S1hg00QMS1iQ1D!sC$QkS1j!uF%RGQ19O1O2!s?$S0S1kQ1Z!zn%SQS1lO2S1mg00T0S1np,3RNGO1!ub$:Q1lQ!wr$!uP0!zn+!zf%2!zi+oO1S1pO1S1q!s7%rO1S1sO2S1tO2S1ug00UYS1vQ!s%7g00V8S1wO1!sc%x!s/%!s3%yO4S1z!ve$mO1S1{g00VWS1|!u#%!tk9H!sh/}Q1tQ1y!sK$5O1S1~p,3RFPg00XGS20!xF$~O2S21Q20g00XaS22g00YAS23O2S24g00YaS25!t7'!um%26!s6$!v'%p!t=&27O2S28Q1jQ1iQ26O2S29Q1h!s4$7O2!s?%g00ZIS2:Q26!s<$S2;O2!#4W$!#4]%2<!s['!si$=g00ZfS2>g00[BS2?!s`%f1O3pB0000i202HapB0120S2@Q2=Q2>!si'!t'/!sF$AQ25Q26Q!zf$2BQ!tq+1b!tq'Q!tl%!sH%C!tl3D!t/&!tW%1b!tW,!tQ'E!tQ1C!tQ3F!w>$Vg00[fS2!z8$>Q2G!~n$\RS2HQ1Nf1O2S2Ig00]0S2JQ1N!sE$]NS2Kg00^2S2L!s;'^]S2Mg00_<S2NQ2Ng00_\S2Og00`<S2PQ!sQ&Q2MQ!sG$Q!sB%`S2Q!~j%aKS2R!td$!xd$Sg00anS2Tg00bUS2UQ1NQ!s<$c8S2V!sO$sO2O3S2!#45$c[S2XO7Q!t:9Q!t5$Q!sm&WQ!sh&!z7$YO3Q2T!sB'S!sB'}O2S2ZO3S2[O4Q2XO7O7g00d;!t-,OO2S2\g00d]f0f2Q!zj$eOS2]Q!{&$eif0f2O2Q23O3dg00f!t2$1if1O3O4S2^i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!xU$4!sr$gQ1hf0Q1Bf0!v0$S2_O2!xf$BQ2_!uY$!sC&!uG$`O2!xz$124f0!}v$O1i257__arith!t5$5i267__sat48!s7$6i27!s7&9!s7$7i28!s7%50!s7$8i29!s7&1!s7$9O:g00g4Q1mQ!#56+O2S2aO6g00gUS2b!sC1Q1P!s7$zQ1{O3O3g00h6S2cQ1A!#3u&4POSTQ2Xp,2stO2S2dg00ieS2efM!#61&LO2S2fp,2gpp,2tpfLfKfJ!sD'MQ1Np,!vG%gO2S2h!s@%!v%%2S2ifI!#=q+fCfBfAf@f?!sf'!#7/4!#75'F!#7D0!sG2!s;/!#4p%jO1S2k!s2%l!#4p&m!#6<+O1S2n!s5/!s;'oO2S2pf>p,2s7p,2s8p,2s9p,3s10!s+$1f=f<f;f:OOp,1F!u4:!s/>!s2'2kO1S2qO1S2r!tO,sO1S2tO1S2u!s7%vO1S2w!s2%!#98+2S2yp,2fcg00kJS2zQ1:O1S2{fSg00klS2|Q1AO1g00m[S2}Q11!#=p$2~!#8',2!s%4!w68!u=2rO1S30!u%+3!ve532!s953g00n>S34Q2~Q33O2O3S35g00o1S36g00o]S37Q23Q!t|&oO1S38!vx'!s4$9O1S3:Q34Q!s?%!t6$!so$;Q2}!s;&1FQ14O1S3<O1S3=!sT-!vW$O!t/'!wF$3>Q1s!sI$>!#5L&3?O5S3@!sq$!sn$Ag010IS3Bg011nS3CQ1:Q!s+@g012[!wX%3Dg013HS3EQ1:f:O2Q3DO4Q!s5%DO2S3F!s8/JO2S3G!sr'D!s<%!zK$!s`&S3H!sS'!}?$O2S3I!tP1!s\&f@!sY+J!s8&HO2S3K!t+43s11!sR+LO4!t\+MO2S3M!u\7!t2'B!s^+N!s8%Q2iO2S3O!u969!sR+P!t0+LO2S3Q!t&8Q2p!sW+R!sU&FO2S3S!tS3<!sN+TO4!u5$2{!wg=!s\'C!s\+U!t?'hO2S3V!u168!sR+W!wD-t!wD$X!t,9?!sY+Y!s8&GO2S3Z!sN3=!sN+[!w@,Q2fO2S3\!u6?A!s_+]!s[&!#6m%1BO2S3^O2S3_!uB43s10!s_+`!wN+KO2S3a!t79>!sV+b!s8&EO2S3c!sN3;!sN+d!wM%O4!#5x7FQ!#4w/3ep,2fcQ2{fSQ!#4e%O7S3fQ20Q!#RW$2~O1S3gO1S3hQ3EQ3gQ35O2S3iO2Q2]Q3hg013jS3jQ1AQ2yO2Q3iO3dQ20Q22g014lS3kO2S3lQ!#?$%15LS3mQ35O1Q3k!sR&1;Q1Zg016LS3n!#Mr$3oO1S3p!tD$oQ1\Q!s?$Q3@Q3AO4O2S3q!tR&pg0178S3r!s{&qO3dg017iS3s!te$!uQ%fSg019]S3tQ19Q2ig01:BS3uQ3>Q19Q3?O3S3vO3S3wQ1yQ1?g01:mQ19g01;V!s-%<4f0O1O4i2:2bspB012:S3xQ3^!#4'$=4S3y!uA%><S3zQ1=O2S3{!u6$zQ1=g01>eS3|g01?NS3!#69$:Q3;f0!|G=!s+%dQ3c!#4`%aQ3HO4S3~Q!#41+!zJ&fIO2S40Q!#3U/NO2S41!su1UQ3OQ!~o%!#3o'RQ3ZQ!{u%S42O4S43!~0C!#6C$S44Q3VQ!}[%!}N+JQ3KQ3b!su%5Q!|d3NQ3GQ!{q%!#47'YQ3SQ3TO4S46!{2&5!{2$!w|&y!{;&3AO2S47O3!{%'O5S48fTO4O2i2;1x!wb$;Q3yg01@>S49Q3fO2S4:g01AES4;Q1AfS!#OT%PQ1Qg01C9S4<!#X3&!#CC%QQ4<!|W'iO2S4=O1S4>!#VF'Q!s7%?!sS'?!s@,!#@/;!#>B02sO1S4@!#=O2!}[%O1S4A!sy2!#Yu%!sC%B!t>4O!s?%C!t`63^O1S4D!tz;!#ZG$O2!uq+!u;6!#DI6!u3=!t8'D!t84!#[O&O2S4EO1S4F!td3!s/,<!#FN'fd!s|/>!sP5!#\A%!x'6!#BZ'!s%tG!ut8!s$K2!tz4!#^N$!u_6g01DaS4GQ!#XF9!s%~!s%~!s%/y!vOF!s$0S4H!s95I!s95J!s95K!s95L!s95M!s95N!#c1&2!#ap+!s$CS4OO3S4P!s:1Q!v$<4N!tF5RQ3^Q3wf8!#;x&QO1Q3E!|o%O2S4SO2S4Tg01FIS4UQ3wQ1t!#_V&g01H;S4VQ4RO1S4WO2g01H[S4XQ1:!sQ$!|5%BQ1C!#;f$O2S4Y!#Hj$2Q1ug01I9S4ZQ2iQ3>Q3?O3g01JjS4[!#6D%sO2O6S4\g01L_S4]!s='Q4RQ!#^T%sO2O4O5O:g01NJS4^Q4:O1O;g01P6S4_!#SA/9!te$:g01QjS4`Q48O1i2<1vpB012<g01RRS4a!sW%!sR$uQ1yQ4\f0O6!s_%T@S4b!sU%S4cO6Q1k!#TO2!#b|>2rO1S4dO1S4eO2S4fO2S4gQ1yO4S4hQ1{Q!#am1}Q4fQ1yQ!#aI&Q21Q24Q28Q2<Q2@Q2AQ2BQ2DQ2EQ!#]G&Q!#]B-Q2IQ!#]-%Q2K!#[=8!#[T?S!#[>54eO2O3S4i!#[;%!#\?F4iQ!#\4'!#[s+Q2\Q2^!#Zx$!#Zl$!#Zc$!#Z[9!vT%j!#Z['4j!#Z[$!#ZQ7!#ZF$!#Z;$!#Z0$!#Y}$!#Yr&Q2aO6Q!#YX9!wT$O3O3Q!#YS,Q2d!#?>%!#@V-!#?p8_!#?p'!#?_$S4k!#Gl%!#GM,T!#Dz&Q2}Q!#U#>!s;+!#U#?!yp%l!~@,m!~S5!#X{3S4oQ!#Tz$4o!xE%pQ36Q!#Tp'!#T:%pO1S4q!#T2+!so$!sU$r!sL&!#TP-!tH$!#TP%3>Q4e!#TH%!yP'sO5S4tQ3AQ3B!#D76!#E_5Q4EO2S4u!#E`&41Q42!#P0$!vy+!#AX5!#Km$wO1S4vO1S4w!up+2S4x!wP5O7S4yQ20Q!#Kg'4pO2S4z!#Kg&Q!#Kb$3eO2Q4zO3dQ!#KR&Q3mQ4p!#KM-!#K54!uk$O4O2S4{!#K5&Q3r!s^%4{!su$!#K'/T!#F$&iQ!#Jy'4sO3S4|O3S4}Q1yQ3xQ4!vA$3yQ!#J:,Q3|Q!#J0'4r!#J0DTQ3S!#J0%Q!#J0$4!wO/!#H-$!#I~-OO2S5!s}144!#I~'!#J@+R!#I/,51!#U,D!#K^$S52!#I{5]Q40Q3Y!tT%!}-2U!}-,!#KJ'J!#KJ+O4S53!#Ix13eQ!#Im154fUO4O2!#Ih'Q49Q4yO2S55Q!#I^$T!#7E$!#<^>R!|v456Q4EQ4}f9!#<^5FO2O2Q4UQ4!#8A$!#9,%4VQ56O1S57O2Q!#<I$4}!#<I+4Y!|`%2Q4gQ!#<9'4sO3Q!#<4&!sF$6S58Q!#</&4eQ56!#</%!sD$4O5O:Q4^Q55O1O;Q!#;}34}!tG$`Q54O!#jv$<Q!#;n'4}Q4gQ1yQ58f0O6Q4cO6g01T\S59!#;{$U:Q3^!}u%5:Q1:Q2]Q1:f0!#;i,!#}a-O2O2S5;O3i2=1!#<[$=S5<Q!su$!sZ0!#?A%!t$%=!s^%>Q!sQ+5;Q5<!u_$:Q5;O2Q5>g01Vg!#~t-1BO2O6!#@;23^O2S5?Q!s{'@!vm$1B!s7%6!u7%Q5@Q5;O3e!s5'!t4$3eg01X^S5Ag01YFS5B!us&3S5Cg01Z2!v''!sn,CQ5;Q1:e!#9d:!|n0!}H1!#5f+50Q!|i'53!#5f%!#57,U!#9aAF!#9R<!#P|4q!{;,D!{N5E!s95F!#9Y%5FO2O3S5Gg01[aQ5B!#92%!#9P-!sf$!#92&8Q!#gM-!t<$!sA,!s\+4qO2O3O4S5H!#9J;!#4y2E!y,'S5I!vb?!#Qg4!#9:/5J!w%5O7!#97/5GO2S5K!#9714xO2Q5K!#9725G!#97@!uX$O4O2S5L!#97-!s^$5L!#]A$\MS5M!|<$:!#4n%!#<U8!s+/[Q3Z!#8K%M!#8K$5N!vP-!#e1%f0O2S5O!#8U0PO2S5P!su052!#8U'!#8o+R!#7a+S5Q!#8UD!#:'$S5R!#8U5!#:'$J!#8U644!#8U'!#9y+]!#9y+O4S5S!xL&!x,-V!x,,O2i2>1tpB012>!}V%f0O5Q4b!#IgDaO2S5T!#IJ$5U!#IJ71a!#IJ~!#IJX1`O2S5VO3S5W!#IMM5WQ2YO3S5X!#IP`!tM%Y!#IP'5Y!#IPz!wZ$!#IP<!{'0!{g1!#3-,PQ!z~'5SO4S5Z!yc<!#IP<!#6^4!#IP<!s>%39O1S5[O1S5\!#6\-]!#6o2!s$3S5^!#7#&^!#7#$_g01^:S5`Q37!#I65!sy$!#6g51^Q!tI$!#IQ+1`!#vs&`!t$%aO4S5b!#7,%!v7&!#Hf5FQ4vO1S5c!tt+2S5d!v^'g01^fS5efVg01_jS5!#AI/4H!sU%gO1S5hg01aLS5iQ5;O1S5jO3S5k!#IE,5l!#740_O2S5m!#7415JO2Q5m!#743_!#74Ab!#74'n!#74/_O1Q5n!#74$boS5o!#IJ-V!#IJ55aO3O3S5pQ1yg01ddS5qQ1y!#?w%5;O2O2Q5kQ1=!#I\6!#6C:!s+%bQ3K!#8%$41Q!#ym$I!#6&+!{=,!#7t$QO2!{l1R!#7q+!#83'R!#6}+!#7nD!#9N&!#7k3UQ3aQ3]!#7k652!#7k'!#97+N!#97+O!#tC&!vi%5JQ47O3S5r!#I@+f0!#I=35lO2S5sg01eaS5tQ1AfV!#IB'4HQ4BQ5pQ5;f;!#Hr5BO2S5uO2S5v!sD$lQ1yO2S5wQ4UQ5pQ1aQ5g!#Ht%5p!#Ht/!|'$2Q5T!#Ht+5a!#Ht,!sF$6S5x!#Ht'1`Q4H!#]}&`!#Ht%<Q4^Q5s!#]x%gVS5y!#Hy1!u4$Q4`Q3|!}3'!v1/O1!#I/+5pQ5TQ1yQ5x!#I/$bO7g01iKS5z!v70f;O5!#7T$Q1i!#7%$2S5{!#7P$!}K'g01k:S5|Q4Q!~+%Q2C!$Bx$1lfS5}Q1AfWQ5fQ1aO1S5~Q1R!}g%60f9Q4bg01n[S61!sN$!wY1g020MS62Q60O1f<Q5vQ2]!wc'g0224S63!sT%O2Q5uO3eS64!wi&62Q4BO1O2S65O:O7Q1X!~N$efWQ5~g023]S66!t%$S67O3O2g025ES68Q1AfX!y3260f=Q64Q65Q4bO;!$I?$Q5efXQ5hQ6!#PW$Fpg0274S69!s_&60O3O4g028^S6:!#>E+`!vV$2:OS6;Q1<Q67O2S6<O1S6=f2Q24O6!$@D&aO2S6>g02:oS6?!si/6=f3!sQ,BQ1aQ6=O2S6@!wH$S6A!y\'!sj$Bg02<`S6C!vb$NQ1aQ1aO3S6DO1S6E!{R$!$J--^!#:>6!#:Y:!s/'2jO1S6FO1S6GO1S6H!#:9<O1O1S6I!t74!s}-!$7G6O4O2S6J!xt$[O1S6Kg02>ES6L!uw%!wM'@4S6M!uK$!#@q%6N!s4'!t?'39O1S6OO1S6PO1S6QO2S6RQ2z!#A0%!s--!t8$SO5S6Tf3f2g02AZS6UQ6DQ1g!vo&6@!{|+!sq%VO3S6W!sG$>!s+&2>O2S6XO2S6YO2f1Q6UQ6WQ6YQ4X!tj$!x5$1~O2S6ZQ6Z!#gm+BQ1`!s?$O2S6[g02B5S6!ws+N!#B'%~!#5M%>S6]!xP%f1O6g02BRS6^!tt$[Q6Zg02BnS6_!#3x'1~O3O4O6Q6UQ2>Q6XQ4b!s2&2>Q4bQ4bO4S6`O4S6aO4!{:$CQS6b!sh&aQ6@Q6TO4eO7S6cg02E6S6d!wY-!sD$S6eg02F_S6fQ1Af^!sF$7!sF'Q2oQ1Wf0fAQ59!#6d$Q1lg02HOS6g!$BU&oQ4VQ1yO1S6hO2S6!|2'j!{m,4Vf0!~X%kQ2oO2O2i2?1n!v8$?g02HiS6lQ!|~%m!|w&!|I%n!#H\Xg02INS6o!$HX82J2S6p!#H}U[Q2T!#Ht%2oO2S6q!#HoM6q!#Ho$6r!sl$S!#Ho'S6sQ2zQ2NO1Q!teW!sw%!#JKI!#J=$!u/+O7O8!#J?D!x[%2`!ul$!xf,!{}%tf0!{k%u!sN&6tQ1Bf1!~D&v!sX+6v!sX&w!xs&!$Nd,!#Jq&p,5FSEP!sv$x!#J|@i2@4cstr!s4$@Q6gQ!z1/!zJ%y!t8&eQ!#7~$5jO2S6zg02JVS6{!#;>%|O6Q!{625|Q1WO1!zs%}!{8$!uQ$@!sw'!#9i-^Q5~Q67O3!|?%O4Q!|]%_!|]26I!$%c+2pO!$\M-6~f1fC!|u/!t`,6I!uD%70!|h%71!tY$kQ6I!vd%012?Q6mQ!|<[Q!|79Q!|2c6IO2S72!|2N72!|2%73!|2374!|2`!sw%!|2P!u/+!|2R6I!{X,I!{X%75!|2&7!z#'75Q!|$'6w!x7+!{u;1O2S77!{uA!{m,!y6&y!s}&eQ6zQ!{J16I!{J&6~!{J&78!{J/!s_&!{J/_!{J+6IQ6~!{J+`!{J21L!$-Y&GQ1yf_O2!{Z+f^!$-v'1Rf]!s3/\!s3/[!s3-!$ec/!s:+3s6i!s725!s734!s733!s732!s731!s730!s712ra!}k/!$+8379!s3/:f2fF!~091LQ4V!#np;!s%;56!#BZ2S7;!#Bm3!x<$<!#30%=!#30%1L!#30Jp-!#Ey$!s%%PQ2Gg02L@g02LlS7>Q1Ng02MUS7?!sG$xO2Q!s<$Q!s7&vQ1wO1O2!s6'wO2O3O3g02N>O2S7@!s{%Q7@!#4?&!vL%A!$_z+2NjS7B!sz$!s+$!$`-$3O2f2g02OHS7C!}p$O4f1Q!s2+S7D!#4~w!#`'$!$`;$!$ef%2S7EQ2ZO3S7F!#<</!#=>F7E!#5',G!#5'+o!#5'U!tL$!tj&4O2S7H!t&&S7I!t$`!#bh%!#J$:!#J731FQ2m!zI6!s$-S7JO2!uw$!ts,K!uuaHQ2Tg02OfS7LQ!#dq/_O2S7MO3!t8+N!#94Ag02PI!s?7f5O6S7!y;I!#:a$EQ5VO3Q!$e@:KO2S7PO3S7Q!#9V,!s$%!#9\@i2A4__x!}}%Ai2B4__x!sB%Bi2C4__p!#xb$C!}{0!#3|&f1Q1}O2!#CJ'6tf1!#:3$R!sG&2!sG$f3O2S7SQ1hQ7Jf!ym$TQ1hf5Q1]f3!vz$O2S7UQ6gf7!#5#&Bf5Q1`O2!$eY'4!u`&V!#:x/!s+5124!s+$A!s+$B!s+$Cf0!#6#+!x:%WQ1aO2p,2lo!#LP%D!#DY&p,4FPLOp,3GLOp,2LOO8!#;qK!#5w$y!#5w%!#;q5!#7Q$5|Q7:!#6[$!#;n-!s\&!#;n-`!#;n'1LQ7:O4Q!#Vf06=f:!#U{$6>Q!#V>3;!sA&AQ6BQ6EQ6JQ6KQ6cQ6eQ6U!#Qj%6YO2Q1gQ1g!#RM/1cQ1cO3S7XQ6XO2S7YO2S7ZQ2>O2!#PU&YQ4bQ6aO4Q6UQ!sB$Q!#S;$7Y!t@$UQ!sd$!#WN&cO2Q6`O4O4Q4b!#Pt%Pm!u&&dQ1Pg02RSS7[g02T:S7\!#TZ7!s--!${,$7[Q7\Q!#UV+bO2S7]!sR7VQ7!$zp&7^O3S7_eS7`Q7_g02UaS7aQ!${/%g!#?m17^f1f0fHQ24O<Q1Y!sN&Q5efg!wh'O3g02WOS7b!${b&h!sA%fHO6Q!${x'Q5e!s?'!sZ&Y<S7cQ1Afi!$|'&!tL1f3fHO:Q1f!y&&i!sd'!$|Z+Q5efj!yA,=!w8$=f0O2S7d!x?$=f0Q5efk!tH,!#uHC6VO2S7e!#uH$7f!#uH76V!#uH~!#uHX6QO2S7gO3S7h!#JKNh!#JK%i!#uH`!tM%!$?r+7!$?r{!wZ$O!#uHG!#l-8EQ1:fTO!$i$/^O2S7k!s8/dO2!#ms1!sh2Z!$aM&7l!#n33gO2S7m!tN?\!sd+n!$[p+!s@$fO2S7o!sV'!$gH&`O2S7p!sl3V!sl+qO!$gHL]!s\+r!#o+5!sR1Y!sR+s!s8&aO2S7t!sN3W!sN+u!#of6!sT2[!sT+v!$:B+!s@$eO2S7w!s\9X!s\+x!s8&_O2S7y!sN3U!sN+z!#pj&S7{!#mT$!#w:'f2!#zrS!$2p:!s/'5[O1S7|!#C5-}!s/'~O!#C[<80!#zm%80O2O3S81Q!#zh:!sw$!sJ$2!$2o5!tJ$!sD$!#zn&6Q!#zn%6Q!s?%4O4S85!#zn%!v3&!$224!#zf/86!vR'Q5ef2Q!#z\1IO1S87O2S88O1S89Q5i!$^H$8:O3S8;!#zZ,8<!#zZ/8!t+$=!#zZ2dO2Q8=!#zZ281!#zZ@!uK$O4O2S8>!#zZ-!s^$8>O3dQ!#zU02!#zU584O3S8?O3S8@Q1yQ!#zS$5?O2S8AQ8;!#zNV7zQ7y!#3`$7w!#3Y17v!#3A3h!#zN17r!~~+!#3X+RQ7tQ!|x%!~RD!#5,'!~H37l!tA&bO2Q7x!}m77n!}U+!#4A'7sQ7pQ!#3w&!#zU0d!#zU$8B!#zU?8<O2S8CQ!#zP$2!#<E%!#X?$!$gG5!$bf4!s/+!$f:&60Q!$[C18DQ4IQ4CQ8@Q3^fD!#{G5CO2S8EO2S8FQ!#{<$8@Q6VQ88!#{<%8@!#{</!|Q$2Q7e!#{<+84!#{<,!sF$6S8G!#{<'6QQ4I!#D6%!sD$!#{<'8CO1O;Q!#{73!t|$!#{7%!}T&!vk/!#{7-8@Q7eQ1yQ8G!#{7'Q!#{2$!vq&8DfD!#{2$!#z}2Q5|Q8!$@:$!#zx&Q!#zs$3Q5fQ6VO1S8HQ4DfFQ4bQ!#zf$3!s|'!vx&62Q4DO1S8IfEQ8F!#zd,Q63!sM%O2Q8EO3eS8J!#z_,C!#3]$K!#z_03Q8HQ66!sz&LO3O2Q!#zU$4!tG2!te$8JQ8K!#zU14Q89Q8L!#zU%Q69!sZ'DO3!#Jc06QQ4V!#iF%8LO2S8MO1S8N!#zF06VO2S8O!#K%-6QQ8N!#zA06VQ8NO2S8P!#zA$8Q!xa'!se$RQ!#z<'6VQ6VO3S8SO1S8T!#K`&L!si%!u'&MQ6!#>3$NQ1^!$^b$8UO2!#J+36SO5S8Vf3f2Q6UQ8S!#L4+8P!xZ+8U!#8F$WQ!#wB+8!#wB06V!#e7$8XQ8X!#wB-6Q!#wB&8YQ!#w='6]!u>%f1O6Q!#v}$8YQ8XQ!#vx&!s]%!#vx%aO4O4Q!#vQ&6VQ8PQ8V!#vQ$8ZQ6d!ur/8VO4S8[!#dD%:!sA$L!sA'!#vG'!#aF66!ws'\!w[,!#v/'8]!#p:'!#`J$lQ!x]%^!xV&!x,%_!#lgq!#t?f!#IBI!#I4$!#t?R!#sr26QO2S8`!#I:'8!#}2$S8a!#sr5Q!#saB!s+$@Q6gQ!w[/6hO2S8b!#sY18:O2S8cQ6{!#>y%d!#V='6}!xH$Q1hQ8P!#s?6:Q8H!~S$!#s?1;!yU26IQ6~f1!yU870!yU&e!t6$]!#rt08^Q!y3s!#q@g!y3P!#q@Q!#ps-!y%'8a!#ps5Q!#pbL!v|&b!#pb'8cQ!xX-78!xX/!#pM5;!xX+!#pM0<!xX2!#pM1v!#pM-u!#nK,ft!s3/s!s3/rO1Q!#nH/8f!#nH97<!yQ&g!yQ&!#m=/!yQ@!#b@/!#l'+Q!#kKD!#ijD!#i2D!#g_D!#foCQ!#fRQ7g!#fR,!#f9S!#f1$!#f%$!#ey57RQ7SQ7TQ!#e+56Q!#e+&!#dz^7W!xY$!#dos!yQ&b!#do'!{~1!#do-8f!#C;%!|8-!#do5<!|8+1LQ8f!#A238N!#do&!#@l6!#do%8QQ8RQ!#@5'8ZQ8[Q7`Q7_Q!#aj+C!}22!#aj%F!#aj5C!tc'O3Q!#ae+D!s<%fF!#ae2D!sU/cQ1AfE!#a`'!tB0f3fF!#a`-E!s_'!#a`0F!v2,=Q!#aV0G!t9-!$zaNIO1S8hO2S8iO2S8j!#ak$8k!#ak78i!#ak~!#akX!u3%lO3S8m!#akM8m!#ak$8n!#ak`!tM%!$4}+8o!#akz!wZ$!#akck!#ak0uO2S8p!s8/{!#akBq!#]1&8q!#UP3~O2S8r!tN?s!sd+s!#ak1}O2S8!#_{'!#ak&wO2S8u!sl3m!sl+v!#akMt!s\+w!#akC!%Kg'8!#`7&xO2S8!#`73n!sN+z!#akEr!sT+{!#ak1|O2S8|!s\9o!s\+}!s8&vO2S8~!sN3l!sN'90!#ak'91!#T0$6!#ak`FQ!#a5?92!#a5%92O2O3S93!#a5%82Q!#`W'8h!#`W%8h!sK%!tn$!#`W&!tw&!$~/8!$JT$vO1S96O1S97O1S98!tO+2S99!#`o?KO1S9:O2S9;O1S9<Q8:O3S9=!#`g,9>!#`g/93O2S9?!#`g186O2Q9?!#`g293!#`g@9!#`g'9@!#`g-!s^$9@!#`gH94O3S9AO3S9BQ1yQ8AQ9=!#`\V90Q8~!~Q%8|!~J28{!~23p+01@!#`_18w!}r+!~L,RQ8yQ!{l%!}FD!#3y'!}<38q!{2&yO2Q8}!|a78s!|I+!#35'8xQ8uQ!~k'!#`_/86!#`_$9C!#`_?9>O2S9D!#`_p!s8&DQ4OO!$8109EQ4KQ4DQ9B!#`j$4T!#`O%9BQ8iQ9;!#`O%9B!#`O/!|I$2Q8j!#`O+9!#`O-!sF$6S9F!#`O'8hQ4K!#Zl%!sD$!#`O'9D!#`O8!ta$!#`O%!}L&!v[/!#`O-9BQ8jQ1yQ9F!#`O99E!#`O>9!$yP$!#`O68iO1S9G!#`O8!v]+8IfEQ4T!#`G1!sE$O2Q4SO3eS9!$_\$lQ8IO2S9I!#`B29GQ!#`:6!t2+!tP$9HQ9I!#`:39<!#`:0!sZ'!#`:28hQ!#`#28iO2S9J!#F9-!sL%!#`#/8!#Zx%9K!#`#$9L!x9'!se$M!#`#+8!sy$3S9NO1S9O!#`#+!si$!tp&!$Y/&8hO2Q!$&I4!#_w$9P!#_w&9N!#_w+9K!$,,$9Q!#_m,!s3$!#_m+8i!#Yd$9RQ9R!#_m-8h!#_m&9S!#_m/!u+$!#_m,9SQ9R!#_m'!s]%!#_m78iQ9KQ9P!#_m$9TQ6d!u`/9PO4S9U!#_m'8i!#H<'9P!#_mB!vz%V!wI,!#_m'9W!#_m0!#YMu!#_Zg!#G1I!#F{$!#_Zb8hO2S9X!#G%'9X!xt&Y!#_Z`!wH/6!t2$Z!#_Z'!#Pm06}!wz$Q1hQ9K!#_G8!~C&!#_G3!y/1!#_GA!y/%[!t6$W!#_G~!#_Gl!xxP!#_G]!xn'9Y!#_G`!v|&Z!#_G<!xX-!#_G7!xX'!#_G2!xX1!#_G0p+01N!#_J,p+01M!#_3,p+01L!s62K!s62J!#_V29\!#_V<!y`%]!y`&!#_V~!#_V~!#_V~!#_V%8l!#_V~!#_V=8h!#_Vi8i!#_Vu!yQ&Z!#_VE9!%,0$2!|G/!#_V7!|G'1LQ9\!#@N6!#_V%!#@C6!#_V%9LQ9MQ!#?d'9TQ9U!#_V5!}A1!#_V?!#B{&!#_V0!s<$!#_V6!sU-!#_V1!tB0!#_V4!s_&!#_V2!v2+!#_V4!t9,!#Z-]p+01B!#Z1/!#3q$2S9^!s;2RO2S9_!#Z:?p+01H!#U['`!#O16UO2S9a!t`BJ!sj+b!#ZC0p+01TO2S9!%xp'R!s?,NO2S9d!su6D!su+e!#W<&f!#ZOF!#6d$!sb'g!#ZRBp+01G!sU+h!s;,OO2S9i!sT6E!sT+j!te%k!#Z^@p+01I!sZ+l!#Za0p+01SO2S9m!sb<F!sb+n!s;,MO2S9o!sT6!&$T'9pO4S9q!#R9,!#X=+f1!%I=D!$=T42!&I&$9!&3d+9s!#Zs4t!#Zs&t!#ZN$ug02ZgS9v!%Hu+!$<i-!si$!%8q+1~!sA'~!%8l-i!%8l&i!s{%wO4S9x!%Hs/!y4/!wY59l!xw$`O4Q9mQ!v50!$=\4!#[k0y!vT5!%Hh19uO2S9!%Zy299O2Q9!%Zy39u!#[=Ax!#[='!%Zy/!s^$9{O3dQ!%HcR9pQ9o!~w%9m!%Hc$9|!~m,9l!~R7VO2S9}!sn1g!~7+!~l,RQ9iQ!{q'~O4S:0!}]B!#4S%S:1!}S59`!tP,PO2S:2Q9n!t&$:3!xB4bQ5O!xB&!#3a&9hQ9dQ9eO4S:!#Zu-!x4-2!%Ho-pB!%Hj$A!z\$h!#^w,wO3S:5O3S:6Q2h!#YO%:!%U:,2g!%|i$:7O2S:8!sK9!%nt%hO2!zz%2Q:8g02[SS:9!t>$>!t8$Q4[!sv'O6!#RJ&!%WL%O1S::Q:7Q2gg02]CS:;Q2gO1O6O6!%JkB2p!#qQ$:<!#qQ-!$e2A9rO1S:=O1S:>!~>4:?!$epP!#3]'2lO1S:!%}%8!t12AQ2o!#s:&4RIMG!#s;%6UQ1hQ:?!%%6$:BQ!#P^&Q:?Q:AO2S:CO2S:Dg02]dS:E!}+%g02^?S:F!s`'Q23O3S:GQ:B!#Bl$Q:BQ:G!s2%g02^\S:H!sS,4Q:GdO4Q!su'Q:FQ6tQ:C!sp+IQ:D!sp'DQ:I!s2'H!sN,4Q:I!&4t$!#qf@!wo$!#>^<!|j/!{w8!#5;'cQ!{f%S:J!{i>Q!%mGU!$Ng-!wv%!%zQ4:L!#8T%:LO2O3S:M!%l{2!%J&-!sg$!sM$N!#8U&^!$O{$:O!sL&:OO2O3Q9wO5S:P!%Z<;!#5,1!#3Q$!$wl'2S:Q!#5>&9}Q9~!#hA$!v@+!%J~797O1S:!%e^+2S:S!#3R6S:T!#8c/:MO2S:U!#8c2yO2Q:U!#8c2:M!#8c@!ui$O4O2S:V!#8c-!s^$:V!%l^4!#lz'pQ!#4s$WQ1yQ3x!v'+!vR$!%lV<:N!%lVC9eQ9d!#9L%c!#9L$:X!wE-b!#9L6WO2S:Y!sn0:1!#9L+!#9f'RQ!#8H,Z!#m1C!#:}%S:[!#9I&S:\!#9L,l!tP,QO2S:]Q9hO!#m=5!#D^%`!#;$-9`!#;$,:^O4S:_!%ll19y!%ll2:`f3!#mE3:TO2S:a!%ll%2!#\E$Q1w!w[,:Wf>!$N04!%#p/O2O2S:bQ4UQ:W!si$!%:e'!${B$!#9{%W!#9{3p!#9{+!#:c+o!s9'4ZQ2p!#:-/!sA&6S:cg02_<!s8$w!#gq%!#Bh$!%la&:a!%la8:WQ!%la$:`!%la4:W!#:>$Q:c!%la'!$,]EQ1DQ!&m+-3<O1S:d!#3~$eO1S:fO2S:gO2S:h!#;E%i!$,p1loQ1]Q1D!s1$O2S:jQ:g!#9i+STK!$,~E!#`,4!$~q-2O2!$~`/:k!#YcB!$-EE!$ya$7EQ!$yV-:l!#Y5'!$/Gb7E!$/G%:f!#77$!$/DN:m!$yn4!u#+2SO3O3S:n!#acK!#Y}$!w0'hf0Q1]f1!$xQ&:o!$/y%1!$y3$!xc%p!#gv':p!$x\'1Q1]f2!$yf%:q!#bF2!#Y|$f0!x}'!#YK$3S:r!#YN@!#=`Bi!$0HK!#651!#:C+:YQ:ZO4S:sQ2{Q:_!#:F%!#9w,3!#=`J!#=f4!#OS66PO1S:t!|Z%!&[w$:v!#=t4w!s95x!#>/&x!yO%y!&++52kO1S:z!#>7,w!#>7&{!sL&26!sD-v!#P%%84O5S:|!#>4/!v1%!vd0!#8?0:Q!#82,:^!#7d$}!#OX9!#=v+S:~O2S;0!w$5O7S;1!#=y0yO2S;2!#=y1:SO2Q;2!#=y3y!#=yA|!#=y&;3!#=y/yO1Q;3!#=y43!#=y&fQ8?O3S;4!#=yQ{!#=yDjQ9i!#=y%a!#\319g!zg-!#<L'XO2S;5!w^1[!#=v'!#>8+RQ!#<r'O4S;6!#=vB!#?O$S;7!#=v';8!x]-bQ9_Q9`!#=i6!#Pt%`!#?E-9l!#?E,;9!tT$!#=f-:S!#=f2;:f4!#=f3;1O2S;;!#=f%3!#m55\!#m51[!#lm1Z!s62Y!s62X!#m51Q4I!xM,;4f=Q!#>H$;4Q:g!#f?%8!&'k+;4!#;|,L!$WN$;<O2S;=Q:h!sK7!#>h$fO2S;!$ob%2Q;=Q4ZQ2f!$f7,!st'!#Qc-::Q;<!#=6&BQ1K!sf&S;?!#}>%;?Q;<Q6_!sH$!sE$3O4O6O6S;@g02`gS;AQ1DQ:fQ1K!$g$+:fO2O5!#?Q&;;!#?Q8;4Q!#?Q$;:!#?Q4;4Q:hQ1yQ;@!#?Q+!#7>1!~{&!~Y7!$:S?!#6F1!s82!#MU-2Q:@O1S;B!#67,;C!#6J2!s$3S;D!#6Z%;DO2O3S;Eg02bRg02c>!#Md5!sx$!#_8+!#6n-!tH$!&i$+6FO1S;F!#5`/6!&O]'S;GQ34Q;FQ;G!tF%HO4S;I!#7,%!vM&22Q1:g02d0S;Jg02dNQ19!zb+!#F6+3O1S;K!$<X<!v^-2t!u}9LO2S;M!si:FQ96O1S;NO1S;O!s[,PO2S;Qn010!s#$20000S;R!#8,6!#8&/;EO2S;S!#8&1;0O2Q;S!#8&2;E!#8&@!vS$!#8&$T!#8&-!s^$;TO3dg02e;Q1!#`a3!#5p4!#5N1:Q!#5N,!#4y$S;Up,1Ff!{/,4!#^1-i2D1y!|/$D!x+%Q;K!#5N%;0Q3uQ;F!s2$HO3O3!s?,47O3!ve-101Q;Rg02fhQ;KQ:~Q;LQ;PQ3A!yH$!%n2&;LO2!s1'PO2O9O4Q4bQ6^Q22!tF$kg02hY!vi&!yX$i4S;V!#48$!#Ti-;WQ;WO2S;X!w2&S;!s]+X!#Z#$;Z!#Yp%;ZQ;Y!#Zn'iQQ!s[$!#Dx%g!s\'Vf1f0!#Zc%Q2]Q1Nf2f1O3S;[!sn&!s;%1f0!sG%!s[%2f1!s[&!sL%S;\Q;[!sF,3!'#-'!tP+j3!t9%f0n20!vb'1!zJ$000i2E1m!wW$E!#}d%!tx%;\pB1!s;$112?f0Q!uy$!$RYZ!#Iy@g02jSS;]!%W]+!$'PD!v<%0f0!u`$124!tq$!$Q#C3i2F1H!s3$FO4Q;Ye!vZ'K!xF$eO4!|h'kQ;KO3g02k:!s6&22g02kVS;^!#Gz0!#iyCnQ:!#v/%9}!#@X1:1!#@X+S;_!#@[+YO2S;`!}417!#@['!#@u+R!#?d+S;a!#WSD!#B1$S;b!#iv5g!~0$l!#@X7[!#@X'!#B#'9b!#B#0cO4S;d!#7@+f0Q;MQ!#5W2!~w+5!~w-!#N/$=!#T0M5O1S;eO2S;fO2S;!&V@%;h!#Ss4:jQ;f!#Sfd!#SJD!#Rjv;!&P<$;!&VfN;!&Vf+!#RQZ!#R@2!w0%!%>$+;!%>$%!#R0:Q!#Qwa;!&Vz:!yv&;Q!y]5!#gvE!s52F!sA96HO1S;k!#>=-l!#>P4!&VW4;n!#Ab&n!w{%o!&VD63O1!#AK,!&U{%S;p!#Q;5!tE$!#z$,^Q;kO1S;!#BO$>Q;q!sb%rO5S;s!#hg5!#3W',2raO2S;tQ!#3&&;c!#yy;!#@Q+O2S;u!}g7S;v!#@@0oO2S;w!#@@2QO2Q;w!#@@3o!#@@As!#@@'x!#@@/oO1Q;x!#QD45!#QD+!#vB';rO3O3S;y!#QO&2ra!v7$!#QK<;p!#QKDhQ:]!#7q$:Y!#7q2[!#7q-z!#7q+ZO2S;!#B#1!$,}+!#83+RQ9m!#6}%S;|!#7qC!#9J%S;}!#7q4!#9M$9bO4S;~!#7t4!#R%%`!#9@-9g!#9@,<0O4S<1!#QQ1;Q!#QQ2<2f6!#QQ4vO2S<3!#QQ%5!#QQ5^!#QQ1]!#Q11\!s62!#Qq6!#QQ/7;!xO%;yf?!#i:82ra!#i6$Q4UQ;yQ;f!$9&+7;!#i3,;y!#Qn/;qO2S<4O2S<5Q;g!sK6;!}?&2Q<5!#Qc+;r!#Qc'!sD$!#Qc0<4!#Qc/!sf%S<!$O{&<6Q<4!#Qc+;q!#Qc'<7Q!#Q^$;eQ1KQ7;!#F_&e!#Q^-<3!#Q^9yQ!#Q^$<2!#Q^5yQ;gQ1yQ<7!#j1V6O1S<8O2S<9O2S<:!#=#$<;!#=#7<9!#=#~!#=#~<8O2O3S<<!#=#M<<!#=#s!w0%=!#=#'<=!#=#~mQ!x6$!#gxB;zQ;tQ;|O4S<>Q2{Q<1!#9[%!#9<,6!#g\P!#X&:!s/$4lO1S<?!#<n%<!$'g3S<A!s95B!#=<%<B!x8%C!#=<3!$7n'^Q!sg$!sM$D!#=75!t@$2O3Q4sO5S<E!#<q/!uy%!#7a4;!$o:%!%u~%2S<F!#7d'!#7S&<0O4!#~W>;NO1S<!'%\+2S<H!w$5O7S<I!#=>/<CO2S<J!#=>2uO2Q<J!#=>2<C!#=>@!uf$O4O2S<K!#=>-!s^$<K!#=>46!#=>+4|O3S<L!#=3&3s0iQ!#=4@<D!#=4D`Q9_!#=4$;5!#=41;7!#=4,<MQ;t!w[4!#=#&!w{+RQ9c!#<3$<N!s^%O!#=&B!#>[$S<P!#=&5[Q:QQ9gO4S<Q!#=&5!$/g+!#>Q':1!#>Q,<R!#gR3;u!#=#3Sf7!#=#3<IO2S<T!#=#%6!#=#5_!#=#1^!#<_1!#=7F!#=#/56!xC&<Lf@!#=$8!%~d$!#=%&<LQ<!#<b&!&lY,<L!#<|/4eO2S<UO2S<VQ<:!sK6;!&v`%2Q<V!#<|+!&l~%!si'!#<|2U!#<|/!sf%S<W!#<|&WQ<U!#<|+4e!#<|+X!#<|%<8Q1K!&mj+<8!#<|/T!#<|8<LQ!#<|%S!#<|4<LQ<:Q1yQ<X!#<|U2qO1S<YO2S<ZO2S<[!#<|%\!#<|8Z!#<|~!#<|~<Y!#7C$]!#<|N]!#<|t!w0$^!#<|+^!#<|~mQ!x6$!#<|<!#4U:<PQ!#9b,!#43&<RO4S<!#}v&!#9>,7!#S`S!#=@<!'Xr,<`!#=&4a!s95b!#==&b!xQ%c!#==2!%dQ-!sg$!sM$d!#==6`!#==%3?O5S<e!#S05!#8`8!#==&1iO2S<f!#8n'!#8]$Q2{Q!vV+!#SM4!#=50g!vu5O7S<h!#=50cO2S<i!#=51<HO2Q<i!#=53c!#=5Ae!#=5'j!#=5/cO1Q<j!#=547!#SM,vO3S<k!#=5+1!#=5Cd!#=5DlQ9m!#=5%`!#=52!$,Q,S<l!wS3<P!$Z54[O2S<!%dL,9a!#<K%nO!%&nD!#>f%S<o!{y/!tZ&7Q:QQ:1!tZ%p!#=?3}!#=?+!$FN'[!#>i+q!s^%r!#=B1<H!#=B3sf8!#=B4hO2S<t!#=B%7!#=B5`!#=B1_!#<z1!#=RF!#}n0!&<r%Q<kfA!#=B:1!#=B-kQ<Z!#=$&W!#=B+k!#=B/1sO2S<uO2S<vQ<[!sK6;!'bF%2Q<v!#=B+3?!#=B'!'@N$!#=B0u!#=B/!sf%S<w!#=B&wQ<u!#=B+1s!#=B+x!#=B&YQ1K!'A7+<Y!#=B/t!#=B9kQ!#=B%s!#=B5kQ<[Q1yQ<x!#S@V7O1S<yO2S<zO2S<{!#=B%|!#=B8z!#=B~!#=B~<y!#7H$}!#=BN}!#=Bt!w0$~!#=B+~!#=B~mQ!x6$!#S@B!#5H7!#9g&<mQ!#5&$S=0Q2{Q<r!#=B&!#9K+8!#S\M!#=3-!#=B3!$<$$O1S=1!#=&3=!'o14=3!#==%=!'o+$=4!#ij5:d!#ij-=!'ng&=5!#=B5!tE$!#ij/:tO1S=!sI%>Q=6!sb%7O5S=8!#=`/=!$V_,!#7]4!#8I'!#=l'2i!$nF'!#7v$S=9Q;{Q<!$e8>!vj42!vO+:O1S=;O1S=<!v@+2S==!wk5O7S=!%At0=4O2S=!%At2<gO2Q=!%At3=4!#>8@!v6$O!sx$!%At/!s^$=@!#>848!#j_5=7O3O3S=A!#>C+2!#>CB=5!#>CDbQ9!'db%;{!$T$$=B!#>F,}!$=0,!{y3o!{y+!#>C'\O2S=C!sM'RQ9}!#=O&=DO4S=E!#>FB!#?w$S=F!#>F5bQ:QQ:!'eR$=G!yg3!#U:%`!}X%!sY&7!#?m'=H!y\%!#>C0g!#>C2=If9!#>C3=>O2S=J!#>C%8!#>C5a!#>C1`!#={1!#>SF!#>C0N!xP&=AfB!#>C:2!#>C,=AQ<z!#>C&V!'Xl$!#>H&=A!#>H/=6O2S=KO2S=LQ<{!sK6;!~7&2Q=L!#>H+=7!#>H'!sD$!#>H0=K!#>H/!sf%S=M!#>H%=MQ=K!#>H+=6!#>H'=N!#>H&yQ1KQ4N!#>H&y!#>H-=J!#>H8=AQ!#>H$=I!#>H4=AQ<{Q1yQ=N!#>HU6PO1S=OO2S=PO2S=Q!#>H$=R!#>H7=P!#>H~!#>H~=O!#7j$S!#>HM=S!#>Hs!w0%T!#>H'=T!#>H~mQ!x6$!#>H<!#4Z-!#3t-=9Q<mQ!#3U$S=U!#:6%!#9M,9!#TVM!#>:?!s%%:e!#=v-V!#>14W!s95X!#>D&X!xH%Y!$%06FQ3<O1!#>I/W!#>I&Z!#>I6V!#>I3eO1S=[!#>I&[!sb%\O5S=]!$jv;!#9U-!#8F'!#>C'3!#>C'!#9n%S=^!#9q$=D!#PT$!w9+!#U94!#>#0_!wX5O7S=`!#>#0YO2S=a!#>#1==O2Q=a!#>#3Y!#>#A]!#>#'b!#>#/YO1Q=b!#>#49!#>#6\!#>#$c!#>#+3!#>#CZ!#>#DgQ9a!vx%<!$}O%=d!wP,<P!#>#<=F!#>#4]O2S=e!sM'RQ:Y!#=0'f!#UDD!'X\%=g!#=|&S=h!#>#,}Q:QQ;7O!$:W/=9Q!#?@';b!#?@-iO4S=j!#=q1==!#=q3kf:!#=q4`O2S=l!#=q%9!#=q5b!#=q1a!#=Q1!#>%F!#=q0M!xB&=cfC!#=q:3!#=q-cQ=P!#=q,M!#=q-c!#=q0[O2S=mO2S=nQ=Q!sK6;!}_&2Q=n!#=q,\!#=q+[!#=q4m!#=q0!sf$S=o!#=q&oQ=m!#=q,[!#=q+p!#=q%=OQ1KQ4M!#=q%=O!#=q/l!#=q9cQ!#=q%k!#=q5cQ=QQ1yQ=p!#kWVrO1S=qO2S=rO2S=s!#=q%t!#=q8r!#=q~!#=q~=!$9I$=u!#=qNu!#=qt!w0$!'%8+=v!#=q~mQ!x6$O!$jOG!#5[$!#9['fO4S=wQ2{Q=j!#=q&!#9?+:!$%cPF!#=q8!%/1$S=x!#=O4!'}t3S=z!#=b&z!x9%{!#=b56O!#=]/y!#=]&|!#=]6x!#=]0b!#=U%1!#lG$=}O5S=~!#Tx0w!#7w2!#7U-!#7}'!#=['4!#=[&S>0!#7q0=i!#Tx>FQ=;O1S>!uv,2S>2!wD5O7S>3!#=]0{O2S>4!#=]2_O2Q>4!#=]3{!#=]A~!#=]&>5!#=]/{O1Q>5!#=]4:!#=]6}O3O3S>6!#=]+4!#=]C|!#=]C:1Q9}!#=]$=C!#k{'=^O4S>7!#=O3g!#=O&S>8!#=R+^O2S>9!sP'RQ;5!wh&O4S>:!#=RB!#?'$S>;!#=R'><!x{,!#?-$;b!#=R4!#>k&;}!#>k,>=!#TB3=_!#=O2>>f;!#=O3>3O2S>?!#=O%:!#=O5c!#=O1b!#=/1!#=_F!#=O0L!x4&>6!&QC6!'&M+!#=O&>6Q=r!#=O,L!#=O,>6!#kd0bO2S>@O2S>AQ=s!sK6;!}Y&2Q>A!#=O,}!#kd+b!#=O3>@!#=O/!sf%S>B!#=O%>BQ>@!#kd,b!#=O'>C!#=O&qQ1KQ4!%k|&=q!#=O->?!#=O8>6Q!#=O$>>!#=O4>6Q=sQ1yQ>C!#kdVIO1S>DO2S>EO2S>F!#=O$>G!#=O7>E!#=O~!#=O~>!$kf$>H!#=OM>H!#=Os!w0%!'7/+>I!#=O~mQ!x6$!#=O<!#4L4!#4&-!#9c%!#4&'>=O4S>!%<@&!#9?,;!$&$P!#=]9!s/&JO1O1S>K!s,%!+:~4>!+:~4>N!#=j%>N!xT%O!#=j2!%?S'1^Q!sg$!sM$P!#=e5!t@$2O3Q94O5S>Q!#S~5!#8g->8Q!#8I+!#7z&!#=O'5!#=O+!#8e/Q2{Q>!%@%:FQ!#=G0S!w-5O7S>!%?y0>OO2S>!%?y2>2O2Q>!%?y3>O!#=G@!ul$!#=G$!%?y/!s^$>!%?y5;!#=G+9AO3S>!%?y'3s5!#=<B>P!#=<D[Q:Y!#=<%e!#=<1X!#=<2>;!#=<+Y!#=<+_O2S>!+YI'RQ;`!{A&!#SeD!#>_$S>[!#jc4!|2&}!#<l$\!#=9/!y/+<P!#>R0]!#=91>2!#=93^f<!#=94TO2S>_!#=9%;!#=95d!#=91c!#<q1!#=IF!#=90K!x1&>WfE!#=9:5!#=9-WQ>E!#<r%9:!#=4+!%@A-L!%xp$>`O2S>aQ>F!sK6;!&7|%2Q>a!#=4+9!%$q+!&-W$!#=40`!#=4/!sf%S>b!#=4&bQ>`!#=4+8h!#=4+c!#=4%>!$@P$!&/E&>D!#=4/_!#=49!%A?&>^!#=45WQ>FQ1yQ>!%A?W8O1S>dO2S>eO2S>f!#=4%g!#=48e!#=4~!#=4~>d!#77$!''+N>h!#=4t!w0$i!#=4+i!#=4~mQ!x6$!#S]B!#57->YQ!#4q'>!#4q/S>jQ2{Q>]!#=4&!#9++<!$%rP!#=49!$VE$S>k!#<l4!$ll4>m!#=#&m!xG%n!#jO6q!#Sk->!$l;%S>o!#=+6k!#Sk/8U!#Sk%!&l9%>pO5S>q!#=B/!v/%!s2&!#7?9!#81'!#=H'6!#=H+r!#7[+S>s!s,%t!$%k=FQ=:!ut%uO!#=U,v!wO5O7S>w!#=U0nO2S>x!#=U2SO2Q>x!#=U3n!#=UAq!#=U'y!#=U/nO1Q>y!#=U4<!#Sv5>p!#Sv$z!#=`+6!#=`Co!#=`C;7Q;5!#=`$>9!#=`/!#=]3[!#jD4`O2S>{!{g-{!#<i%O4S>|!#=]A!#?$%S>}!#=]:<P!sp%~!yD1!}$'<o!}$/!#=Z2!%?>3?0f=!#=Z4wO2S?1!#=Z%<!#=Z5e!#=Z1d!#=:1!#=jF!#=Z0J!x'&>zfF!#=Z:6!#=Z-zQ>e!#Sm,J!#Sm-z!#=_0UO2S?2O2S?3Q>f!sK6;!}[&2Q?3!#=_+>p!#=_+U!#=_3?2!#=_0!sf$S?4!#=_%?4Q?2!#=_,U!#=_'?5!#=_&dQ1KQ4J!#=_&d!#=_-?1!#=_9zQ!#=_$?0!#=_5zQ>fQ1yQ?5!%?M;!~}&!~Q7Q!%w3J!#7:72Q!#L~$O1S?!'Yc4?7!s958!#7#%?!$kV$?9Q!%wL-!#6Y-!sd$!%?:+!sA06!#ca0_!#ca&_!s{%:O4S?;!#6t?!$|M%spO2S?<Q!#6F$!#Le:!#66-?=!#666!#63/?9O2S?>!#632vO2Q?>!#632?9!#63@!u>$O4O2S??!#63-!s^$??O!%wB=!#4$->~Q5O!#3B5>r!#3B+S?@!u|+!u]-!&V;,O!%tk1!#7>,?:O3O3S?A!vt$!}#&?!$32'DO2S?B!sB9!|a%iO2S?CO2S?DQ?B!sK37WO2S?EQ?D!se6;!xi&2Q?EQ:!#8~$>!t`$!#^q&_!~&47W!~&0!%[%%?F!~&'FQ7W!#^q,_!~&'!~o1CQ1DQ:;Q1D!%us$g02m=S?G!yq%1!%v+&!+Ov%2nnp,2rag030\Q!%c~$2S?HO2S?IQ!+P,&g031DS?JQ19f0g031iS?KQ19g032NS?LO2S?MO3g0333S?N!${j&!#Dw$=!+P;0^!'_g&?O!t-+Q!t%$Q?IQ!s}$f0!|Y$!so9N!%AK&!%,_$?PQ1N!sl0!t6$f0O2!ss%Q?OO2S?Q!sw1i2G1z!s|$G!tm%!%']'!sq-f0Q!s^3!uH0!s>+Q!+SN,!sS520!sS0O2!t+%!t@%?Q!vV$4\!sD'!#eN&?PO2Q!w}$!s='BQ?P!zS$Q:;Q?P!s;$!uo4!sM&?H!z;%!u52e!w64!sG4?Lg036JO!$pq%!tt%:5O3S?RQ4Z!s6%!%j?%!tO2?RQ?MO3S?S!v90!+SQ;!~l2?<Q!~M%S?T!~P<!#8l3!#8o-FQ:=!#8/4U!#8/&!#G$$?Vg038!#H+'i!#7k+!sc$!#8-+1!%5z2!zw%!%w#$3S?W!#7u%!t|'!ui'!#4U6!#740VO2S?X!#741?=O2Q?X!#743V!#74AW!#74'Y!#74/VO1Q?YO!&/PU;bQ;`!#EP%Z!#EP@}!#EP4!}L$!#N9,<m!#D\%!#\+C!#Fm%S?!#\+;<o!sm$?<!s<&=9Q!#Fc+r!#Fc-!#9'$!%Od,>!#9&5!zg/!+Pb%g038_Q1Af=!&@M'!#EL1f!#EL1e!#E+1!#E\F!&Ks/?\f>fG!#V|~!#VeN7P!%pb'!#UxS!#Uu'1K!#U]Z8!&DH$!wE+!#H%&5|Q?!&Gt%O4!%OdxQ;]!u}'Q!%sa-!%OjK!t|$Bf0!uu$!#D%%!ut%f0Q1D!%OzB!sm%Q1DQ7<O3!#;3%7<!s:$!v2$@!v2$f0!%Kk%Gf1Q1D!+{V$!sF$?!vR&DO4g03:L!#6q+49g03<8S?]Q!~h%!s/~!s/A=!s%$gQ2]Q49f?Q3BQ2e!}9$p,2sp!,Q},>f=f<p,3s0ip!$g|$2hf;f:f9f8f7f6f5p,3s2!sC$3!s+$4!s+$5!s+$6i!,P;>4f3f2f1!,P;%!#7`40!#V~,?^O3Q1g!&M4+f0!s7&!,e#'!s7'XQ1Af0O!'lI$!wY$0!wY,!s;$@!s;'FpQ9E!s;&!s>+!&Y/'!s6'!&^q%O2Q2]p,2Stp,2s!s'%O3S?_O2!s$,S?`O2i2H2m'!y5$HO2i2I2t6!s4$IO2i2J2t5!s4$JO2i2K2t!y_%KO2i2L2t!{8%LO2i2M2a7!s4$MO2i2N2a!sl%NO2i2O2a!sl%OO2i2P2a!sl%PO2i2Q2a!sl%QO2i2R2a!#6i$RO2i2S2a!#P:$SO2i2T2t!sB%TO2i2U2t!sB%UO2i2V2t!,`h$VO2i2W3ms!uI%W!#:ZD<PQ<!$ry%?!#:Z@!#9m+!#;2$S?a!#:k4cO2S?b!#:k+=eQ=F!#:kH{!s|&c!#:k:=g!#:k3!tF+bO2S?!#A^'rQ=C!#;B%!#L}+!zs4@!zs/eg03<RS?fQ!~O~!~OT!x-E!v^+>!v^'g!v4,jO2S?h!xL%!s;'20O2S?i!xYI!sp+hO2S?j!t0&k!xf422!&|e'>!&Sm,lO2S?l!su,?!%w7%?m!y%H!sn+iO2S?n!u>%!y3:!t2,b!t2&o!yD<21O2S?!'ke&>r!t7,kO2S?q!ss-!+[D$S?r!ybBO!#F9,?^O3Q?`!#Al%H!s-&I!s-&J!s-&K!s-&L!s-&M!s-&N!s-&O!s-&P!s-&QO!~y+!~s'!~m'!~g'!~a%S?s!}@$Q!{2~!{2A!{%\!w4'tQ!x\'!w`+oO2S?u!ztRgO2S?v!s{&w!zt+!xi,RQ?qQ!xK'!zL9?k!z1;!{+%!yx0?!&ZY&>rQ?hQ?g!yMBN!yM-!#=p;!zp$!#=s~!#=sL!{?~!{?=p+01b!{4~!{49!{'\9!z-&xQ!#6/%!zN,nO2S?y!{'RfO2S?z!s{&{!{',i!{'-!z%,!{':w!{'<r!{'5u!{'-nQ?t!{'BM!{'K0!~#$!{-~!{-~!{-^p+01a!z~~!z~0!zu[=e!yx&|Q!#60%!z@,mO2S?}!zuReO2S?!'<j$S@0!zu,u!zu-!ys,!zu:{!zu<!#D:4?y!zu-jQ?x!zuBL!zuJ1o!}q$!v#$!zx~!zx~!zxT!&8<+!zt~!zk_C!yn&1Q!#5p%Q?l!z^RdO2S@!$&o%@3!z^,y!z^-!y\,!z^9@0!z^<t!z^5}!z^-vQ?|!z^BK!z^K!zY&+01l!z^2!x6+!ze~!ze~!ze;!z]~!zT_!#SN%S@4Q!#5O%Q?q!zT@?!%/~+!y4,R!y4/!z6:3!z6<x!z65l!z6-zQ@1!z6BJ!z6K!z1&+01k!z6;!z?,!z=~!z=~!z=0p+01]!z1p!z$R?cQ!#4`%Q?h!yoAm!yo,l!yo-!xm,!#<_9o!yo<|!yo5q!yo-~Q@4!yoBI!yoK!yj&+01j!yoDp+01f!yr~!yr~012Pp+01\!yjg!yaSa!#Xw&Q?n!yaAr!ya,q!ya-!x_,!ya:m!ya;!zA%!ya1h!ya,@2Q?c!yaBH!yaK!y\&+01i!yaHep+01d!yd~!ydxp+01[!y\^!ySS[!#`X&Q?j!ySA!$nU'!xQ-R!xQ/!yS:r!yS<4!yS5n!yS,?bQ?a!ySBG!ySK!yN&+01h!ySHdp+01cp+01b!yV~!yVnp+01Z!yNU!yER>}!#dv&Q?v!yEAt!yE,!xC+R!xC/!yE:g!#:U;c!yE5j!yE-dQ?[!yEBF!yEK!y@&+01g!yEH!y@%p+01ap+01`!yH~!yHdp+01Y!y@L!y7S[!#n|&Q?z!y7Ax!y7,j!y7-!x5,!y7:t!y7<a!y75v!y7-ZQ>}!y7BE!y7K!y2&+01f!y7H!y2-p+01_p+01^!y:~!y:Zp+01T!y2C!y%S;!#l|&Q?~!y%A|!y%,v!y%-!x#,!y%:x!y%<[!y%5z!y%,>{Q>!#3:BD!y%K!x|&+01e!y%H!x|4+01]!y%\p+01X!y+rp+01S!x|:!xsR=g!#jl&Q@2!xs@@1!xs,!wq+R!wq/!xs:|!xs;!yS%!xs1~!xs-ZQ>;!xsBC!xsK!xn&+01d!xsH!xn4+01\!xs`Wp+01V!xvhp+01R!xn1!xeSF!#h\&Q?b!xeA4!xe,~!xe-!wc,!#Y691!xe<!~Z5@2!xe-9!$,\%!xe>B!xeK!x`&+01c!xeH!x`4+01[!xe`Vp+01Up+01T!xh^p+01Q!x`$!xWR<o!#fH&Q?d!#83@c!xW+!wU,R!wU/!xW:!$+^;!y7%!~>1!$3~'r!$3~-!xW<A!xWK!#J6,!xWH!xR4+01Z!xW`!xR%p+01Sp+01R!xZTf@Q6U!xF&?e!ueA!#FV-!ueG!u`4+01Y!ue`!u`-p+01Q!ue<!$7i,O3S@!,`x$!$?^'@O3S@6Q!$?a/!s:$7Q!$?d'@O2S@8Q!$?g'@!$?g+S@9Q!$?R'@!$?j+S@:Q!$?m-@!$?m&S@;!s9+!$?p%S@<O2S@=Q?_O2S@>O2S@?O2S@!tF$AO2S@BO2Q20!w_%O2Q@5eQ6UQ@6Q@BfC!s1$7Q@AfB!s1$8Q@@fS!s1$9Q@?f0!s1$:Q@>fR!s1$=Q?_!s/$;Q@<fKfLO4Q20!$AB+O2!{|'!s$G!#>=%?sO2eO5Q!&pN,g03<l!yX8!yI-!xs],1F!xS$!w<$!//Q+!-09-!//0&!/-z9Q2g!'<G%!zr+1m!uy$!-r~'RQ?eO4ei2X2STpB212X!s+$Fi2Y2FR!s2$YODi2Z3sfE!s5$ZODODi2[3sfA!s7$[OD!s-YQ!&t;4!&|p$!&jA-!&|q-4eQ;Kf0O!$Lx$FOD!t$5i2\4Heqm!s6$\i2]2m!-v}$]!s+$Xi2^2WM!s2$^i2_2MU!s2$_i2`3dW!sm%`i2a3dSC!s3$ai2b9diet_hull!s9$bi2c3dHd!s3$ci2d3dH!s@%di2e3dHa!s3$e!s+$Yi2f3GO!v{%fi2g5GUAR!t7%g!t0%!s{%!st%!sm%!sf%i2h2C!&x?$hi2i2MI!s2$ii2j2HB!s2$j!up'!s+$\i2k2m!$PB$k!s+$!x<%!$Q@$_!s+$`!tBA!s+$Y!s+$!-|`$g!sVF!-{Z$i!s+$!t`2!s+$!wB&!s+$!tZ~!tZ=!s-&Z!z@F2efLQ!-{c/KfJfIQ2hQ2i!-{=6f>Q1Uf=!~%>!-y]$f9!#7j%2!'[V+R!{C0i2l4SPH!xT%lpB0!vR$0!vR$0!vR$0!uP$0!v$$0!ye$m2FC!s2$!'%?$Yi2n3x3!$M/$ni2o3x3!$M-$oi2p3x29!s3$pi2q3x28!s3$qi2r3x2!#;m$ri2s3x2!sZ%si2t3x1!sZ%ti2u3x1!sZ%ui2v3x1!$OW$vi2w3x1!$OV$wi2x3x1!$OU$xi2y3x1!$OT$yi2z3x1!$OS$zi2{3x1!tC%{i2|3x1!u+%|i2}3x1!tP%}i2~2x!t5%~i302x!t4$30i312x!t3$31i322!/'w$32i332w!t>$33i342w!t=$34i352w!t<$35i362w!sV%6i372j!t:$3!t4%ko").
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
      rw_cells bsegs m1 q (frame j0 w1 w2 w3 w4) ->
      rw_cells bsegs m1 Fp (file_cells flags wend (B + zlength buf) B wfn B bufsize fd mode lbf tail) ->
      rw_cells bsegs m1 got_ssp [C8 (Z_to_bv 64 ssp_guard)] -> rw_cells bsegs m1 ssp_guard [C8 canary] ->
      mem_inv bsegs m1 ->
      munch [(bv_unsigned sp - 112, bv_unsigned sp); (Fp + 32, Fp + 64)] m m1 -> wmono bsegs m m1 ->
      stk bsegs m1 lo q ->
      0 <= c < iov_total iov -> iov_total iov <= 67108864 ->
      implAM RNG (stdio_write_loop fuel fd (iov_advance iov c)) st POST
          (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -112)) gp tp x5 x6 x7 (Z_to_bv 64 (zlength s)) (Z_to_bv 64 Fp)
                   (Z_to_bv 64 c) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 iovcnt) (Z_to_bv 64 iovp) x20 (Z_to_bv 64 ssp_guard)
                   (Z_to_bv 64 (iov_total iov)) s7 s8 s9 s10 s11 x28 x29 x30 x31)
              F (Z_to_bv 64 0xc32d4) fc None m1 (seg_rom bsegs)).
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
        sysret_fast 0xc32cc%Z;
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
                F (Z_to_bv 64 0xc31b4) fc None m (seg_rom bsegs)).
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
      change (bytes_at bsegs m S (to_bytes s)) with (boxed (bytes_at bsegs m S (to_bytes s))) in SRC.
      change (bytes_at bsegs m B (to_bytes buf)) with (boxed (bytes_at bsegs m B (to_bytes buf))) in BUFB.
      pose proof (munch_refl [(bv_unsigned sp - 112, bv_unsigned sp); (Fp + 32, Fp + 64)] m) as MU.
      pose proof (wmono_refl bsegs m) as WM.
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
        sysret_fast 0xc3244%Z;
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
      rw_cells bsegs m Fp (file_cells flags wend (B + zlength buf) B wfn B bufsize fd mode lbf tail) ->
      bytes_at bsegs m B (to_bytes buf) ->
      bytes_at bsegs m S (to_bytes s) ->
      a0 = Z_to_bv 64 Fp -> a1 = Z_to_bv 64 S -> a2 = Z_to_bv 64 (zlength s) ->
      (fd = 1 \/ fd = 2) ->
      stk bsegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - STDIO_WRITE_DEPTH) -> (GLOBALS_TOP <= lo) ->
      ssp_cells m canary -> mem_inv bsegs m ->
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
                F (Z_to_bv 64 0xc31b4) fc None m (seg_rom bsegs)).
  Proof.
    intros until canary. intros FC BUFB SRC -> -> -> FD ST LO GLO SSP MI Fp0 FPLO FSEP1 FSEP2 B0 BS0 BUFLE BShi S0 Shi SEPS SEPB RSTK RFP RB RS RIMG SP47 B47 S47.
    eapply stdio_write_body; eassumption.
  Qed.
End StdioWrite.
End CANSEC1.
