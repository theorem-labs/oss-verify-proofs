(* reloc-zl14c 006c9de24cc699aade9045752ffd0aed *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import Stdio_pure.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import AImg F_syscalls StdioFiles Stdio_kit MonadF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import SysStepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_stdio_write () := KReplay.lz_vm "#$aFI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00!sH<4list00C99OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8rw_cellsC:!t2s4UnpW5AsanW4AImg5asegsC56Stdlib6ZArith6BinInt1Z3addC!w|@;bv_unsigned!x'>Z03!w^G1C=!uh~=F_stdio_write7CANSEC1:StdioWrite4Body5frame!wA~nW!tA%Files:file!x\&!yht4Spec6Prelim7zlengthI!wk?0!um~nW:F_syscalls7got_sspK!|tA2I!|tx5Cells4cell00K!t1~!t1%1!|QA7Z_to_bv!wB~!wB09ssp_guard!wDB1!#5:x3Mem7mem_inv!t0y5Frame5munch!#7n<prod!#9h-!sF81!#5r<sub!#5H?2!uS~e5wmono!t0~e3stk!zwAD!#8J,_in_range!w625Logic3and00!vi<2le!vh@!wK=2lt!trA:bv_modulus!t1,5Lists7ListDef6Forall02!yA<3na!#>0w4LibA5ExecF6acc_inK!tQ@2!sEA1!tp{StepF=rng_acc_litZ'K!xU72eq01!}#=bool!}#?!sF$!xZ=>pow_pos_nonneg!}O=pow!zD84True!zE>:pow!t'&I4!sJ&9micromega:ZM!s1';!s_%!w$$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'0C!su;5eKind!wa=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr02!stD3Op203!spE!sIF1K!v=A1!v|<8B!uJ&C!yM@CZ!sT$Checker_sou!wY4!|V,0!srA=!sr0C!y{<4find!#5PB!}j-!sG90!#3`~F<sf_evtF_step!#:q~3mkR!xS<!#O`&!#=Mu6Common8PropExec7seg_romK!#RoC!#DiAD!#Di%_obligation_1K4ELinuxProcessSemantics5Riscv5Instr5instr06!sRHmsize04!w`y6MState2MS!tZA7Prelude4tree02!sSO1!xbD1C!su:?!s<2>!t,$!sE+:fetch_wo!#Gr>bool02!t0Z8is_ecallI!xDM0C!v;ADecodeC:d!s-$_any!xIy8!~<$ast?sf_install_loa!#VQA6bv_addC!xPIsex!#D1Eextract!#E<=N!xsM6BvBase@le_bytes_to!xq&!xQX>machine_result01!xYA3Sem4core00K!sOJ1!vjI9bvmap_setI!u@Y=!u@'state!#^bz!ym0load8_direct!#Tx~!#Tx$2!t1~!t1&5!vS~Fast=sf_addr_ztobv!#G2;6of_natC!#@,68eq_trans!#;p~!#;p$9b_add!~B$!v5x4StepD!#Q{'!#<=&add!wM~Fast6!wM$2!t4~Fast7sf_refl!#CE~FAeff_fp!}A$_intro!#4FD3eff!#Qf~epF;sf_acc_convK!#Ou<1!{I<ind_r!{I~!{I&5!z,~!{E$F!{E7_rC!wkD5alu64!#DQGaluop!x?w!#Ga3alu_add!#FcM:!|s~Fast8sf_congT!tbN7!#D=Y<write_to_mem!uNy3Mem2wa!t'}3le8!wY~Fast@!#EG,store!#CaQ=!|8$!#Cf&!t{~!t{'!ts$!#@V&!#5m~FB!#7T%!t@$!#7U$!#4&}>!#zi&_boun!#5<y!#Au$:!t6%size!#>j~!#nw%!v^&c!y7~!t>$A!v_+!t?%ok!vb~s5c!v]}!t0%7cell_at!t2~s6!w\~!w\%!{=,writ!vO~ls8!vO$up!|Jz3TacA!yq%lb_of!}^&!#Y#;!$#'$!tZ~!tZ%u!tZ-!t:|5dfact!t-}?!#3&%tx!#G=%!t8|4ib!#kf$!#FI53and!#Fd97f_equal!sC86eq_sym!#P0;9add_assoc!wh~ib!#5H{3Tac9!wh+!t2}@!#32'frame_h!#la8or!#tH44Znat5Nat2Z9i!#uN&!#q;E8!sJF6!uhzMem:!#3'$_le!tW7!#vF:!#rJD5Psatz06!sOK2!tLN1!#wl?3!sD@!#twE4!wXF3!zB}6wds_okI!}_}wdesc!$5cz!t0-1!vC}>munch!#=h$_w!#F&zFrame;wmono!#>{~3Tac;stk!uE&h!#QRM!#N[u!#Tt28!#Tt%i!#9T;7add_0_r!#:975proj!$6X=leb!#c_<leb_l!w<z!#`m14!t4~!t4,!#x?N5!sRG;branch_cond02!#D:;4negb!#mpH6bv_eqb!v,~!#Z#-1!t6~Fast<sf_!vA&pc!z_=2!z_=eqb!$'9'4Bool!s'$>negb_false_iff!{%=eqb_eq!$/BH1!#Cc;i!#H&v!$:1,4evtF!wQy4Step@!#cU&lit_self!#4f~!#4f$6v!#4d$!#yf?9bv_!#eG$!#{-En!sKFnot!#f'D2w!{]z!$'#%6ret_pc!t2~te;!t2%_fold!uC~te6w1_lit!#67M4!#>M~;stk_release!}I~cF9evtF_don!$H582ex!$B>3!s@,1C<!tit!$YSM@!sE-_post".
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
Definition STDIO_WRITE : Z := 0xc1f88.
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
              F (Z_to_bv 64 0xc201c) fc None m1 (seg_rom asegs)).
    Proof.
      ltac2:(KReplay.run1z (kr_t_F_stdio_write ()) [] "#/D/p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q10Q11Q15!s\%<O1pB1!t=$=g002]S1>Q1<O1S1?Q1:!s%hg003=S1@g004aS1AfIg006IS1Bg006fS1CQ19p,2spO2S1Dg007PS1E!ua27nS1FQ1FQ!ug'GO1S1H!s2%IO1S1JO1S1KO2S1Lg008SfHfGfFfEfDO5O4Q1@Q1AfJp,2Fpg00:\p,5flagsp,4wendQ1Bp,!tb$<OS1Mg00>5S1Np,3bufO2O2S1Op,1Bp,3wfn!s0%7bufsizep,2fdp,4modep,3lbfp,4tailO;!tH+Kg00>Sg00@CS1Pg00@cS1Qg00BFS1Rg00CiS1SQ19g00DOS1TO2S1UO1g00FAS1VQ1QO1O3!sv+LQ1TQ1PQ1QQ1Rp,6canaryO1Q!sQ+S1WO4g00FaS1XQ1AfMO2g00HCS1YQ!tQ$IeS1ZQ1NQ1NO2S1[g00JES1\!s9%g00JeS1]Q!w[$KBS1^Q!w+%_O2Q1DO4!tN$[Q!sW'!va$2FpQ1^Q!z@%`O2S1a!s>0!zS$bO2S1cO4!t{$[!uN$3S1dp,1mfNO3g00K`S1eQ1A!s9$O!s9$MBS1fQ1AfPp,2loQ1L!uU$Nb!yV,g00OUS1gg00P0S1hg00PLS1iQ1D!sC$PjS1j!uF%QFQ19O1O2!s?$QoS1kQ1Z!zn%RPS1lO2S1mg00RoS1np,3RNGO1!ub$:Q1lQ!wr$!uP0!zn+!zf%2!zi+oO1S1pO1S1q!s7%rO1S1sO2S1tO2S1ug00TSS1vQ!s%7g00U2S1wO1!sc%x!s/%!s3%yO4S1z!ve$mO1S1{g00UQS1|!u#%!tk9H!sh/}Q1tQ1y!sK$5O1S1~p,3RFPg00W<S20!xF$~O2S21Q20g00WVS22g00X6S23O2S24g00XVS25!t7'!um%26!s6$!v'%p!t=&27O2S28Q1jQ1iQ26O2S29Q1h!s4$7O2!s?%g00Y>S2:Q26!s<$S2;O2!#4W$!#4]%2<!s['!si$=g00Y[S2>g00Z7S2?!s`%f1O3pB0000i202HapB0120S2@Q2=Q2>!si'!t'/!sF$AQ25Q26Q!zf$2BQ!tq+1b!tq'Q!tl%!sH%C!tl3D!t/&!tW%1b!tW,!tQ'E!tQ1C!tQ3F!w>$Vg00Z[S2!z8$>Q2G!~n$[GS2HQ1Nf1O2S2Ig00[eS2JQ1N!sE$\CS2Kg00\gS2L!s;']RS2Mg00^1S2NQ2Ng00^QS2Og00_1S2PQ!sQ&Q2MQ!sG$Q!sB%US2Q!~j%`@S2R!td$!xd$Sg00`cS2Tg00aJS2UQ1NQ!s<$amS2V!sO$sO2O3S2!#45$bPS2XO7Q!t:9Q!t5$Q!sm&WQ!sh&!z7$YO3Q2T!sB'S!sB'}O2S2ZO3S2[O4Q2XO7O7g00c0!t-,OO2S2\g00cRf0f2Q!zj$dDS2]Q!{&$d^f0f2O2Q23O3dg00eJ!t%$if1O3O4S2^i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!xU$4!sr$gQ1hf0Q1Bf0!v0$S2_O2!xf$BQ2_!uY$!sC&!uG$`O2!xz$124f0!}v$O1i257__arith!t5$5i267__sat48!s7$6i27!s7&9!s7$7i28!s7%50!s7$8i29!s7&1!s7$9O:g00eiQ1mQ!#56+O2S2aO6g00fJS2b!sC1Q1P!s7$zQ1{O3O3g00fkS2cQ1A!#3u&4POSTQ2Xp,2stO2S2dg00hUS2efM!#61&LO2S2fp,2gpp,2tpfLfKfJ!sD'MQ1Np,!vG%gO2S2h!s@%!v%%2S2ifI!#=q+fCfBfAf@f?!sf'!#7/4!#75'!s/2F!sJ7!s8%!#4p%jO1S2k!s2%l!s,%m!#6:+!s7%n!s71!s;%oO2S2pf>p,2s7p,2s8p,2s9p,3s10!s+$1f=f<f;f:OOp,1F!u44!tb2!s%5!sA'2kO1S2qO1S2r!tQ/s!s,%tO1S2u!tp22S2vp,2fcg00j5S2wQ1:O1S2xfSg00jWS2yQ1AO1g00lAS2zQ11!#=g$2{!#7z,!tb;!w35!sD/rO1S2|!tv,}!tj21S2~!s9430g00ldS31Q2{Q30O2O3S32g00mWS33g00nCS34Q23Q!t|&oO1S3!#:0'!s4$6O1S37Q31Q!s?%!t6$!so$8Q2z!s;&1FQ14O1S39O1S3:!sT-}!sT%!t/&!w=$3;Q1s!sI$;!#5C&3<O5S3=!sq$!sn$>g00noS3?g010OS3@Q1:Q!s+@g011<!wX%3Ag011iS3BQ1:f:O2Q3AO4Q!s5%DO2S3C!s8/JO2S3D!sr'A!s<%!zB$!s`&S3E!sS'!}6$O2S3F!tP1!s\&f@!sY+G!s8&HO2S3H!t+43s11!sR+IO4!t\+MO2S3J!u\7!t2'B!s^+K!s8%Q2iO2S3L!u969!sR+M!t0+LO2S3N!t&8Q2p!sW+O!sU&FO2S3P!tS3<!sN+QO4!u5$2x!wg=!s\'C!s\+R!t?'hO2S3S!u168!sR+T!wD-t!wD$U!t,9?!sY+V!s8&GO2S3W!sN3=!sN+X!w@,Q2fO2S3Y!u6?A!s_+Z!s[&!#6d%1BO2S3[O2S3\!uB43s10!s_+]!wN+KO2S3^!t79>!sV+_!s8&EO2S3`!sN3;!sN+a!wM%O4!#5o7!#3s,2uO1S3bO1S3cO1S3d!#38'2S3ep,2fcQ2xfSQ!#4}%O7S3fQ20Q!#Rf$2{O1S3gO1S3hQ3BQ3gQ32O2S3iO2Q2]Q3hg012KS3jQ1AQ2vO2Q3iO3dQ20Q22g013MS3kO2S3lQ!#?7%13mS3mQ32O1Q3k!sR&1;Q1Zg014mS3n!#N%$3oO1S3p!tD$oQ1\Q!s?$Q3=Q3>O4O2S3q!tR&pg015YS3r!s{&qO3dg016JS3s!te$!uQ%fSg0189S3tQ19Q2ig018^S3uQ3;Q19Q3<O3S3vO3S3wQ1yQ1?g019IQ19g01:2!s-&Pf0O1O4i2:2bspB012:S3xQ3[!#4C$;PS3y!uA%<XS3zQ1=O2S3{!u6$zQ1=g01=AS3|g01=jS3}Q35!xQ$8f0!|_=!s+%aQ3`!#4x%^Q3EO4S3~Q!#4I+!zb&fIO2S40Q!#3m/NO2S41!su1RQ3LQ!#3/$!#4/'OQ3WQ!|5%S42O4S43!~HC!#6[$S44Q3SQ!}s%!}f+GQ3HQ3_!su%5Q!||3KQ3DQ!|1%!#4O'VQ3PQ3QO4S46!{J&5!{J$!w|&v!{S&3>O2S47O3!{%'O5S48fTO4O2i2;1x!wb$;Q3yg01>ZS49Q3fO2S4:g01?aS4;Q1AfS!#Oc%PQ1Qg01APS4<!#XB&!#CR%QQ4<!|o'iO2S4=O1S4>!#VU'Q!s7%?!sS'?!s@,!#@>;!#>W-!s;12rO1S4@!#=k'4A!#=~2!}r%O1S4B!t82!#ZC%!sC%C!tU4O!s?%D!tw63[O1S4E!u9;!#Zm$O2!v0+!uR6!#@t4FQ!u3=!t8'E!t84!#[u&O2S4FO1S4G!td3!s/,<!#Ft'fd!s|/>!sP5!#\g%!xB6^!wI1!s%nG!ut8!s$K2!tz4!#^t$!u_6g01C3S4HQ!#Xl9!s%~!s%~!s%/y!vOF!s$0S4I!s95J!s95K!s95L!s95M!s95N!s95O!#cW&2!#b>+!s$CS4PO3S4Q!s:1R!v$<4O!tF5SQ3[Q3wf8!#<7&QO1Q3B!|o%O2S4TO2S4Ug01DVS4VQ3wQ1t!#_|&g01FCS4WQ4SO1S4XO2g01FcS4YQ1:!sQ$!|5%BQ1C!#;}$O2S4Z!#IA$2Q1ug01GAS4[Q2iQ3;Q3<O3g01HmS4\!#6[%sO2O6S4]g01J]S4^!s='Q4SQ!#^z%sO2O4O5O:g01LCS4_Q4:O1O;g01MjS4`!#Sg/9!te$:g01OYS4aQ48O1i2<1vpB012<g01PAS4b!sW%!sR$uQ1yQ4]f0O6!s_%QjS4c!sU%S4dO6Q1k!#Tu2!#cJ;4@O1S4eO2S4fO2S4gQ1yO4S4hQ1{Q!#b31}Q4fQ1yQ!#ag&Q21Q24Q28Q2<Q2@Q2AQ2BQ2DQ2EQ!#]e&Q!#]`-Q2IQ!#]L%Q2K!#[[8!#[r?S!#[\54eO2O3S4i!#[Y%!#\]F4iQ!#\R'!#\9+Q2\Q2^!#[>$!#[2$!#[%$!#Zy9!vT%j!#Zy'4j!#Zy$!#Zo7!#Zd$!#ZY$!#ZN$!#ZC$!#Z8&Q2aO6Q!#Yv9!wT$O3O3Q!#Yq,Q2d!#?M%!#@e-!#@#8\!#@#'!#?n$S4k!#H;%!#G\,T!#E1&Q2zQ!#UN>!s;+!#UN?!yp%l!~8,m!~K5!#YA3S4oQ!#UI$4o!xE%pQ33Q!#U?'!#Ta%pO1S4q!#TY+!so$!sU$r!sL&!#Tw-!tH$!#Tw%3;Q4e!#To%!yP'sO5S4tQ3>Q3?!#DF6!#En5Q4FO2S4u!#Eo&41Q42!#PW$!vy+!#Ag4!#Kv/4v!w@5O7S4wQ20Q!#Kf'4pO2S4x!#Kf&Q!#Ka$3eO2Q4xO3dQ!#KQ&Q3mQ4p!#KL-!#K44!u[$O4O2S4y!#K4&Q3r!s^%4y!su$!#K&/T!#F#&iQ!#Jx'4sO3S4zO3S4{Q1yQ3xQ4F!v:$yQ!#J9,Q3|Q!#J/'4r!#J/DQQ3P!#J/%N!#J/$4|!w?-!#H,$!#I}-OO2S4}!sk044!#I}'!#J?+O!#I--~!#UDD!#K]$S50!#Iz5ZQ40Q3V!tT%!|v2R!|v,!#KI'G!#KI+O4S51!#Iw13eQ!#Il152fUO4O2!#Ig'Q49Q4wO2S53Q!#I]$T!#75$!#<F>S!|f454Q4FQ4{f9!#<F5GO2O2Q4VQ4{Q4f!#8m'4WQ54O1S55O2Q!#<1$4{!#<1+4Z!|P%2Q4gQ!#;y'4sO3Q!#;t&!sF$6S56Q!#;o&4eQ54!#;o%!sD$4O5O:Q4_Q53O1O;Q!#;e34{!tG$aQ52O!#k+$<Q!#;V'4{Q4gQ1yQ56f0O6Q4dO6g01RFS57!#;c$RdQ3[!}e%58Q1:Q2]Q1:f0!#;Q,!#}o-O2O2S59O3i2=1b!t=$=S5:Q!su$!sZ0!#?%%!t$%;!s^%<Q!sQ+59Q5:!u_$:Q59O2Q5<g01TL!$#&-1BO2O6!#?{23[O2S5=Q!s{'>!vm$1B!s7%6!u7%Q5>Q59O3e!s5'8!s5%g01V>S5?g01VfS5@!us&3S5Ag01WR!v''!sn,AQ59Q1:e!#9T:!|n0!}H1!#5V,}Q!|i'51!#5V%!#57,U!#9QAF!#9B<!#9l-!s+%q!{;,B!{N5C!s95D!#9I%5DO2O3S5Eg01Y<Q5@!#8z%!#9@-!sf$!#8z&5Q!#gd-!t<$!sA,!s\+4qO2O3O4S5F!#9:;!#4y2B!y,'S5G!vb?!#QO5FQ3cO1S5!#}j+2S5I!w15O7!#9?/5EO2S5J!#9?14vO2Q5J!#9?25E!#9?@!u`$O4O2S5K!#9?-!s^$5K!#]H$YhS5L!|D$:!#4v%!#<M8!s+/XQ3W!#8S%J!#8S$5M!vX-!#eP%f0O2S5N!#8]0PO2S5O!su050!#8]+!#8w'O!#7i+S5P!#8]D!#:3$S5Q!#8]5!#:3$G!#8]644!#8]'!#:%+Z!#:%+O4S5R!xT&!x,-V!x,,O2i2>1tpB012>!}^%f0O5Q4c!#IWDaO2S5S!#IB$5T!#IB71a!#IB~!#IBX1`O2S5UO3S5V!#IEM5VQ2YO3S5W!#IH`!tM%X!#IH'5X!#IHz!wZ$!#IH<!{'0!{g1!#36+5OQ!z~'5RO4S5Y!yc<!#IH<!#6f4!#IH<!s>%36O1S5ZO1S5[!#6d-\!#6w2!s$3S5]!#7/&]!#7/$^g01[PS5_Q34!#I-5!sy$!#6o51^Q!tI$!#II+1`!#w:&`!t$%`O4S5a!#75%!v7&!#H^4!#6B0b!vV'g01\<S5cfVg01]@S5d!#AI-4I!sU%eO1S5fg01^]S5gQ59O1S5hO3S5i!#IE,5j!#7+0^O2S5k!#7+15IO2Q5k!#7+3^!#7+Aa!#7+'l!#7+/^O1Q5l!#7+$`;S5m!#IJ-V!#IJ55`O3O3S5nQ1yg01akS5o!~|$C!sD$9O2O2Q5iQ1=!#I\6!#6;:!s+%_Q3H!#7y$41Q!#z+$F!#5z+!{5,!#7l$QO2!{d1Q!#7i'!#8'+O!#6u+!#7fD!#9F&!#7c3RQ3^Q3Z!#7c650!#7c+!#9/'K!#9/+O!#tZ&!vi%5IQ47O3S5p!#I@+f0!#I=35jO2S5qg01bhS5rQ1AfV!#IB'4IQ4CQ5nQ59f;!#Hr5CO2S5sO2S5t!sD$lQ1yO2S5uQ4VQ5nQ1aQ5e!#Ht%5n!#Ht/!{{$2Q5S!#Ht+5`!#Ht,!sF$6S5v!#Ht'1`Q4I!#]e&`!#Ht%<Q4_Q5q!#]`%dXS5w!#Hy1!u4$Q4aQ3|!}''!v1/O1!#I/+5nQ5SQ1yQ5v!#I/$cO7g01fHS5x!v70f;O5!#7L$Q1i!#6y$2S5y!#7H$!}K'g01h2S5zQ4R!~+%Q2C!$C-$1iYS5{Q1AfWQ5dQ1aO1S5|Q1R!}g&}f9Q4cg01kIS5~!sN$!wY1g01m6S60Q5}O1f<Q5tQ2]!wc'g01nXS61!sT%O2Q5sO3eS62!wi&60Q4CO1O2S63O:O7Q1X!~N$cfWQ5|g020<S64!t%$S65O3O2g021_S66Q1AfX!y33}f=Q62Q63Q4cO;!$IM$Q5cfXQ5fQ65O3!sW$g023IS67!s_&5}O3O4g024nS68!#>=+`!vV$26ZS69Q1<Q65O2S6:O1S6;f2Q24O6!$@R&aO2S6<g027:S6=!si/6;f3!sQ,BQ1aQ6;O2S6>!wH$S6?!y\'!sj$@g028fS6A!vb$NQ1aQ1aO3S6BO1S6C!{R$!$J<-^!#:H6!#JT1!#:`1FQ2jO1S6DO1S6EO1O1S6FO1S6!#o#=S6HQ!#r[=!$7X6O4O2S6I!xw$[O1S6Jg02:FS6K!uz%!wP'<0S6L!uN$!#@l%6M!s4'!t?'36O1S6NO1S6OO1S6PO2S6QQ2w!#A'%!s--!t8$RO5S6Sf3f2g02=QS6TQ6BQ1g!vr&6>!|#+!sq%UO3S6V!sG$>!s+&2>O2S6WO2S6XO2f1Q6TQ6VQ6XQ4Y!tj$!x8$1~O2S6YQ6Y!#gX+BQ1`!s?$O2S6Zg02=lS6[!wv'N!#A~%~!#5P%>S6\!xS%f1O6g02>IS6!tt%ZQ6Yg02>eS6!#3{+1~O3O4O6Q6TQ2>Q6WQ4c!s2&2>Q4cQ4cO4S6_O4S6`O4!{=$?HS6a!sh&aQ6>Q6SO4eO7S6bg02@hS6c!wY-!sD$S6dg02BLS6eQ1Af^!sF$5!sF'Q2oQ1Wf0fAQ57!#6g$Q1lg02D7S6f!$Bf&oQ4WQ1yO1S6gO2S6h!{I&i!{p,4Wf0!~[%jQ2oO2O2i2?1n!v8$?g02DQS6kQ!}%%l!|z&!|L%m!#HWXg02E6S6n!$Hi82EZS6o!#HxU[Q2T!#Ho%2oO2S6p!#HjM6p!#Hj$6q!sl$S!#Hj'S6rQ2wQ2NO1Q!teW!sw%!#JFI!#J8$!u/+O7O8!#J:D!x[%2`!ul$!xf,!{}%sf0!{k%t!sN&6sQ1Bf1!~D&u!sX+6u!sX&v!xs&!$Nu,!#Jl&p,5FSEP!sv$w!#Jw@i2@4cstr!s4$@Q6fQ!z1/!zJ%x!t8&eQ!#8%$5hO2S6yg02F>S6z!#;A$6{O6Q!{625zQ1WO1!zs%|!{8$!uQ$>!sw'!#9l-^Q5|Q65O3!|?%O4Q!|]%_!|]26H!$%N+2pO!$\^-6}f1fC!|u/!t`,6H!uD&~!|h%70!tY$jQ6H!vd%012?Q6lQ!|<[Q!|79Q!|2c6HO2S71!|2N71!|2%72!|2373!|2`!sw%!|2P!u/+!|2R6H!{X,H!{X%74!|2&75!sN&74Q!|$'6v!x7+!{u;1O2S76!{uA!{m,!y6&x!s}&eQ6yQ!{J16H!{J&6!$Ja$2S77!{J/!s_&!{J/_!{J+6HQ6}!{J+`!{J21L!$-D&HQ1yf_O2!{Z+f^!$-a'1Rf]!s3/\!s3/[!s3-!$et/!s:+3s6i!s725!s734!s733!s732!s731!s730!s712ra!}k/!$'{378!s3/9f2fF!~091LQ4W!#ns;!s%;54!#BZ2S7:!#Bm3!x<$;!#30%<!#30%1L!#30Jp-!#E|$!s%%PQ2Gg02Gcg02HOS7=Q1Ng02I8S7>!sG$xO2Q!s<$Q!s7&vQ1wO1O2!s6'wO2O3O3g02I!t`$?!s{%Q7?!#4?&!vL%@!$`3+2JMS7A!sz$!s+$!$`?$3O2f2g02JkS7B!}p$O4f1Q!s2+S7C!#4~w!#_~$!$`L$!$ew%2S7DQ2ZO3S7E!#<</!#=>F7D!#5',F!#5'+n!#5'U!tL$!tj&4O2S7G!t&&S7H!t$`!#bc%!#J$:!#J:61FQ!$[$2!s$5S7IO2!u|$!tx,J!uzaGQ2Tg02KIS7KQ!#dq/_O2S7LO3!t8+M!#99Ag02Kl!s?7f5O6S7N!y@H!#:f$DQ5UO3Q!$eV:KO2S7OO3S7P!#9[,!s$%!#9a@i2A4__x!~&%Ai2B4__x!sB%Bi2C4__p!#xj$C!~$0!#4%&f1Q1}O2!#CO'6sf1!#:8$Q!sG&2!sG$f3O2S7RQ1hQ7If!yr$SQ1hf5Q1]f3!vz$O2S7TQ6ff7!#5+&Bf5Q1`O2!$eo'4!u`&U!#:}/!s+5124!s+$A!s+$B!s+$Cf0!#6++!x:%VQ1aO2p,2lo!#LU%D!#D^&p,4FPLOp,3GLOp,2LOO8!#;vK!#5|$x!#5|%!#;v5!#7V$5zQ79!#6`$!#;s-!s\&!#;s-`!#;s'1LQ79O4Q!#Vn06;f:!#V'$6<Q!#VF3;!sA&?Q6@Q6CQ6IQ6JQ6bQ6dQ6T!#Qo%6XO2Q1gQ1g!#RR/1cQ1cO3S7WQ6WO2S7XO2S7YQ2>O2!#PZ&XQ4cQ6`O4Q6TQ!sB$Q!#S@$7X!t@$TQ!sd$!#WV&cO2Q6_!#w?$c!#Py%LP!u&&dQ1Pg02N1S7Zg02OSS7[!#T_7!s--!${C$7ZQ7[Q!#U[+bO2S7\!sR7VQ7Z!#8u&]O3S7^eS7_Q7^g02Q5S7`Q!${E%g!#?r17]f1f0fHQ24O<Q1Y!sN&Q5cfg!wh'O3g02R^S7a!${x&h!sA%fHO6Q!$|6'Q5c!s?'!sZ&TFS7bQ1Afi!$|A&!tL1f3fHO:Q1f!y&&i!sd'!$|p+Q5cfj!yA,=!w8$=f0O2S7c!x?$=f0Q5cfk!tH,!#uHC6UO2S7d!#uH$7e!#uH76U!#uH~!#uHX6PO2S7fO3S7g!#JPNg!#JP%h!#uH`!tM%i!#I1'7i!#uHz!wZ$O!#uHG!#l68BQ1:fTO!$iG/^O2S7j!s8/dO2!#m{1!sh2Z!$al&7k!#n;3gO2S7l!tN?\!sd+m!$[w+!s@$fO2S7n!sV'!$gg&`O2S7o!sl3V!sl+pO!$ggL]!s\+q!#o45!sR1Y!sR+r!s8&aO2S7s!sN3W!sN+t!#on6!sT2[!sT+u!$:J+!s@$eO2S7v!s\9X!s\+w!s8&_O2S7x!sN3U!sN+y!#pr&S7z!#m\$!#wB'f2!#zrS!$2x:!s/'5ZO1S7{!#C5-!$st%S7}O!#C[=~!#zm%7~O2O3S80Q!#zh:!sw$!sJ$1!$2w5!tJ$!sD$2!#zn%6P!#zn%6P!s?%3O4S84!#zn%!v3&!$2:5!uL$3bO1S85O1S86!t}+2S87!vb'Q5cf2Q!#zt1JO1S88O2S89O1S8:Q5g!$^H$8;O3S8<!#zr,8=!#zr/80O2S8>!#zr2bO2Q8>!#zr280!#zr@!u[$O4O2S8?!#zr-!s^$8?O3dQ!#zm02!#zm583O3S8@O3S8AQ1yQ!#zk$5=O2S8BQ8<!#zfV7yQ7x!#3p$7v!#3i17u!#3Q3h!#zf17q!#36'!#3h+OQ7sQ!}0%!~bD!#5='!~X37k!tA&bO2Q7w!}}77m!}e+!#4Q'7rQ7oQ!#4/&!#zm0b!#zm$8C!#zm?8!vn$DQ!#zh$2!#<U%!#XT$!$g^5!$bf4!s/+!$f:&5}Q!$[C18EQ4JQ4DQ8AQ3[fD!#{_5DO2S8FO2S8GQ!#{T$8AQ6UQ89!#{T%8A!#{T/!|a$2Q7d!#{T+83!#{T,!sF$6S8H!#{T'6PQ4J!#DF%!sD$!#{T'8DO1O;Q!#{O3!t|$!#{O%!}d&!vk/!#{O-8AQ7dQ1yQ8H!#{O'Q!#{J$!vq&8EfD!#{J$!#{=2Q5zQ8E!~>%!#{8%Q!#{3$3Q5dQ6UO1S8IQ4EfFQ4cQ!#z~$3!s|'!vx&60Q4EO1S8JfEQ8G!#z|,Q61!sM%O2Q8FO3eS8K!#zw,D!#3]$L!#zw03Q8IQ64!sz&MO3O2Q!#zm$4!tG2!te$8KQ8L!#zm14Q8:Q8M!#zm%Q67!sZ'EO3!#Js06PQ4W!#i[%8MO2S8NO1S8O!#z^06UO2S8P!#K9-6PQ8O!#zY06UQ8OO2S8Q!#zY$8R!xa'!se$SQ!#zT'6UQ6UO3S8TO1S8U!#Kp&K!si%!u'&LQ6Q!za$NQ1^!$o0$8VO2!#J<36RO5S8Wf3f2Q6TQ8T!#LD+8Q!xZ+8V!#8V$XQ!#wW+!s3$!#wW+6U!#eL$8YQ8!#wW/6P!#wW&8ZQ!#wR'6\!u>%f1O6Q!#w:$8ZQ8YQ6!{\,!#w5+`O4O4Q!#vf&6UQ8QQ8W!#vf$8[Q6c!ur/8WO4S8\!#dY%:!sA$M!sA'!#v\'!#a[66h!w4&]!w[,!#vD'8^!#pO'!#`_$kQ!x]%_!xV&!x,%`!#l|q!#tTf!#IRI!#ID$!#tTR!#t/26PO2S8a!#IJ'8!#}`%8b!#t/5Q!#svB!s+$@Q6fQ!w[/6gO2S8c!#sn18;O2S8dQ6z!#>y%e!#VM'6|!xH$Q1hQ8Q!#sT6:Q8I!~S$!#sT1;!yU26HQ6}f1!yU9~!yU&!s4$8^!#s108_Q!y3s!#qUg!y3P!#qUQ!#q0-!y%'8b!#q05Q!#pwL!v|&c!#pw'8dQ!xX-77!xX/!#pb5;!xX+!#pb0<!xX2!#pb1v!#pb-u!#n`,ft!s3/s!s3/rO1Q!#n]/8g!#n]97;!yQ&h!yQ&!#mR/!yQ@!#bP/!#l@+Q!#k`D!#j#D!#iGD!#goD!#g#CQ!#fbQ7f!#fb,!#fIS!#fA$!#f9$!#f157QQ7RQ7SQ!#e<56P!#e<&!#e2^7V!xY$!#e#s!yQ&c!#e#'!{~1!#e#-8g!#C;%!|8-!#e#5<!|8+1LQ8g!#A238O!#e#&!#@l6!#e#%8RQ8SQ!#@5'8[Q8\Q7_Q7^Q!#az+C!}22!#az%F!#az5C!tc'O3Q!#au+D!s<%fF!#au2D!sU/bQ1AfE!#ap'!tB0f3fF!#ap-E!s_'!#ap0F!v2,=Q!#af0G!t9-!$zaM1IO1S8iO2S8jO2S8k!#a{$8l!#a{78j!#a{~!#a{X!u3%mO3S8n!#a{M8n!#a{$8o!#a{`!tM%p!#?W+p!#a{z!wZ$!#a{ck!#a{0uO2S8q!s8/{!#a{Bq!#]A&8r!#UP3~O2S8s!tN?s!sd+t!#a{1}O2S8u!sV'!#a{&wO2S8v!sl3m!sl+w!#a{Mt!s\+x!#a{C!%L>'8y!s8&xO2S8z!sN3n!sN+{!#a{Er!sT+|!#a{1|O2S8}!s\9o!s\+~!s8&vO2S90!sN3l!sN'91!#a{'92!#T0$7!#a{`FQ!#aE?93!#aE%93O2O3S94!#aE%81Q!#`g'8i!#`g%8i!sK%5O4S96!#`g%!tw&!$\W4!#`W/9!#`W@LO1S98O2S99O1S9:Q8;O3S9;!#`O,9<!#`O/94O2S9=!#`O187O2Q9=!#`O294!#`O@!uC$O!sx$>!#`O-!s^$9>!#`OH95O3S9?O3S9@Q1yQ8BQ9;!#`DV91Q90!~9%8}!~228|!}r3p+01@!#`G18x!}Z+!~4,OQ8zQ!{T%!}-D!#3a'!||38!#ka&yO2Q8~!|I78t!|1+!~u+8yQ8vQ!~S'!#`G/87!#`G$9A!#`G?9<O2S9B!#`Gp!s8&EQ4PO!$8-09CQ4LQ4EQ9@!#`R$4U!#`7%9@Q8jQ9!#`7&9@!#`7/!|1$2Q8k!#`7+95!#`7,!sF$6S9D!#`7'8iQ4L!#ZT%!sD$!#`7'9B!#`78!ta$!#`7%!}4&!v[/!#`7-9@Q8kQ1yQ9D!#`799C!#`7>9!$yP$!#`768jO1S9E!#`78!v]+8JfEQ4U!#`/1!sE$O2Q4TO3eS9F!#`/%8JO2S9G!#`&29EQ!#_z6!t2+!tP$9FQ9G!#_z39!#_z1!sZ'!#_z28iQ!#_g28jO2S9H!#Ey-!sL%!#_g/8j!#Z`$9I!#_g$9!#eJ&!se%K!#_g+8jQ8jO3S9LO1S9M!#_g+!si$!tp&!$Y+&8iO2Q!$&A4!#__$9N!#__&9L!#__+9I!$+}$9O!#_U,!s3$!#_U+8!%<\$S9PQ9P!#_U-8i!#_U&9Q!#_U/!u+$!#_U,9QQ9P!#_U'!s]%!#_U78jQ9IQ9N!#_U$9RQ6c!u`/9NO4S9S!#_U'8j!#G|'9N!#_UB!vz%T!wI,!#_U'9U!#_U0!#Y5u!#_Bg!#FqI!#Fc$!#_Bb8iO2S9V!#Fi'9V!xt&W!#_B`!wH/6gO2S9X!#_B'!#PU06|!wz$Q1hQ9I!#_/8!~C&!#_/3!y/1!#_/A!y/%Y!t6$U!#_/~!#_/l!xxP!#_/]!xn'9W!#_/`!v|&X!#_/<!xX-!#_/7!xX'!#_/2!xX1!#_/0p+01N!#_2,p+01M!#^s,p+01L!s62K!s62J!#_>29Z!#_><!y`%[!y`&!#_>~!#_>~!#_>~!#_>%8m!#_>~!#_>=8i!#_>i8j!#_>u!yQ&X!#_>E9Z!#BB%!|G-!#_>7!|G'1LQ9Z!#@N6!#_>%!#@C6!#_>%9JQ9KQ!#?d'9RQ9S!#_>5!}A1!#_>?!#B{&!#_>0!s<$!#_>6!sU-!#_>1!tB0!#_>4!s_&!#_>2!v2+!#_>4!t9,!#Yn]p+01B!#Yq/!#3q$2S9\!s;2RO2S9]!#Yz?p+01H!#UC'^!#O16UO2S9_!t`BJ!sj+`!#Z'0p+01TO2S9a!s\'O!s?,NO2S9b!su6D!su+c!#V|&d!#Z7F!#6d$!sb'e!#Z:Bp+01G!sU+f!s;,OO2S9g!sT6E!sT+h!te%i!#ZF@p+01I!sZ+j!#ZI0p+01SO2S9k!sb<F!sb+l!s;,MO2S9m!sT6!&$k'9nO4S9o!#R9,!#X=+f1!%I=D!$=L42!&I8$9p!#ZH+q!#Z[4r!#Z[&r!#Z6$sg02UlS9t!%Hu+!$<a-!si$!%8i+1~!sA'~!%8d-!#[3&1!#[3%uO4S9v!%Hs/!y4/!wY59j!xw$]O4Q9kQ!v50!%Hh785O1S9w!#[s-x!v\5!%Hh19sO2S9y!#[E197O2Q9y!#[E3s!#[EAv!#[E'z!#[E/sO1Q9zO3dQ!%HcR9nQ9m!#3#$9k!%Hc$9{!~u,9j!~Z7VO2S9!#[d09e!~?+!~t,OQ9gQ!{y'}O4S9~!}eB!#4[%S:!%Z>59^!tP,PO2S:1Q9l!t&$:2!xJ4`Q5N!xJ&!#3i&9fQ9bQ9cO4S:3!{j/x!#cA4O7!#A}%>Q5?!zd$h!#_#,uO3S:4O3S:5Q2h!#YW%:5!#YW+2g!%|p$:6O2S:7!sK9!%nd%hO2!{&%2Q:7g02VXS:8!t>$;!t8$Q4\!sv'O6!#RR&!%WT%O1S:9Q:6Q2gg02XCS::Q2gO1O6O6!%JkB2p!#qA$:;!#qA-!$e7A9pO1S:<O1S:=!~F4:>!$euS!#3J$2lO1S:?!sw3!s$5S:@Q2o!#s&&4RIMG!#s'%6TQ1hQ:!${R$S:AQ!#Pf&Q:>Q:@O2S:BO2S:Cg02XdS:D!}+%g02Y?S:E!s`'Q23O3S:FQ:A!#Bt$Q:AQ:F!s2%g02Y\S:G!sS,4Q:FdO4Q!su'Q:EQ6sQ:B!sp+HQ:C!sp'CQ:H!s2'G!sN,4Q:Hd!zN$!#qV@!wo$!#>f<!|j/!{w8!#5C'aQ!{f%S:I!{i>Q!%m?U!$Ng-!wv%!%zg4:K!#8\%:KO2O3S:L!%ls2!%J&-!sg$!sM$M!#8]&^!$O{$:N!sL&:NO2O3Q9uO5S:O!%ZD;!#5,1!#3Q$!$wq'2S:P!#5>&9|Q9}!#hI$!v@+!#mM4!#8X/:Q!#3J6S:R!#8[/:LO2S:S!#8[2xO2Q:S!#8[2:L!#8[@!ua$O4O2S:T!#8[-!s^$:T!%l^4!#lz'pQ!#4k$UQ1yQ3x!u{+!vJ$!%lV<:M!%lVC9cQ9b!#9D%a!#9D$:V!w=-`!#9D6WO2S:W!sn0:!%Zz+!#9^+OQ!#8@,X!#m1C!#:u%S:Y!#9A&S:Z!#9D,j!tP,QO2S:[Q9fO!#m=5!#D^%]!#:x-9^!#:x,:\O4S:]!%ll19x!%ll2:^f3!#mE3:RO2S:_!%ll%2!#\E$Q1w!w[,:Uf>!$Mp4!%#m/O2O2S:`Q4VQ:U!si$!%:b'!${?$!#9s%U!#9s3p!#9s+!#:[+o!s9'4[Q2p!#9~/!sA&6S:ag02Z<!s8$w!#gq%!#Bh$!%la&:_!%la8:UQ!%la$:^!%la4:U!#:6$Q:a!%la'!$,EEQ1DQ!&m:-39O1S:b!#3v$cO1S:dO2S:eO2S:f!#;=%g!$,X1loQ1]Q1D!s1$O2S:hQ:e!#9a+STK!$,fE!#`,4!$~n-2O2!$~]/:i!#YcB!$-,E!$yY$7DQ!$yN-:j!#Y5'!$//b7D!$//%:d!#7/$k!$/+M:k!$yf4!u#+2SO3O3S:l!#acK!#Y}$!w0'hf0Q1]f1!$xI&:m!$/a%1!$y'$!xc%n!#gv':n!$xT'1Q1]f2!$y^%:!#h'3!#Y|$f0!x}'!#YK$3S:p!#YN@!#=XBg!$00K!#651!#:;+:WQ:XO4S:qQ2xQ:]!#:>%!#9w,3!#=XJ!#=^4!#OS66OO1S:r!|Z%!&\5$:t!#=l4u!s95v!#>#&v!yO%w!&'t52kO1S:x!#>/,u!#>/&y!sL&26!sD-t!#P%%83O5S:z!#>+/!v1%!vd0!#8?0:P!#82,:\!#7d${!$f-=!v''2tO1S:|O1S:}O1S:~O1S;0!u`+;1O2S;2!wH5O7S;3!#>A0wO2S;4!#>A1:QO2Q;4!#>A3w!#>AAz!#>A&;5!#>A/wO1Q;5!#>A43!#>A&fQ8@O3S;6!#>AQy!#>ADhQ9g!#>A%_!#\S19e!{/-!#<l'XO2S;7!w~1Y!#>>'!#>X+OQ!#=:'O4S;8!#>>B!#?o$S;9!#>>';:!x}-`Q9]Q9^!#>16!#Q4%]!#?e-9j!#?e,;;!tT$!#>--:Q!#>-2;<f4!#>-3;3O2S;=!#>-%3!#mU5\!#mU1[!#m51Z!s62Y!s62X!#mU1Q4J!xM,;6f=Q!#>h$;6Q:e!#f_%88!#>c';!&$A-L!$WV$;>O2S;?Q:f!sK7!#?0$fO2S;@!$f?&;?Q4[Q2f!$f?,!st'!#Q{-:9Q;>!#=V&BQ1K!sf&S;A!#}^%;AQ;>Q6^!sH$!sE$3O4O6O6S;Bg02[bS;CQ1DQ:dQ1K!$g0+:dO2O5!#?q&;=!#?q8;6Q!#?q$;<!#?q4;6Q:fQ1yQ;B!#?q+!#7^1!#3C%!~Y7!$:[?!#6f1!s82!#Mm-2Q:?O1S;D!#6W,;E!#6j2!s$3S;F!#6z%;FO2O3S;Gg02]Hg02^4!#M|5!sx$!#_X+!#76-!tH$!&i_+6DO1S;!%_8-FQ6!t^+S;IQ31Q;HQ;I!tF%JO4S;K!#7M%!vM&22Q1:g02^fS;Lg02_DQ19!zb+!#FV+3O1S;M!#N9512!vp3!&oF$!u}5NO2S;O!si6!#7d-!{I$Qn010!s#$20000S;R!#7u6!#7r/;GO2S;!#O52;!{f$!#O53;G!#7r@!vC$!#7r$!#O5/!s^$;TO3dg02`1Q1!#`i3!#5`4!#5>1:P!#5>,!#4i$S;Up,1Ff0!u[+4!#^9-i2D1y!{w$D!wt%Q;M!#5>%;2Q3uQ;H!s2$JO3O3!s?,47O3!ve-101Q;Rg02aYQ;MQ;1Q;NQ;PQ3>!y8$!}b';NO2!s1'PO2O9O4Q4cQ6!vX$;MQ3kg02cE!vi&!yH$c`S;V!#4$$!#Tq-;WQ;WO2S;X!w2&S;Y!s]'X!#Z/$;Z!#Yx%;ZQ;Y!#Zv'd=Q!s[$!#E0%g!s\'Vf1f0!#Zk%Q2]Q1Nf2f1O3S;[!sn&!s;%1f0!sG%!s[%2f1!s[&!sL%S;\Q;[!sF,3!'#L'!tP,_!t9%f0n20!vb'1!zJ$000i2E1m!wW$E!#}t%!tx%;\pB1!s;$112?f0Q!uy$!$RQZ!#J1@g02e?S;]!%Wj+!$'`D!v<%0f0!u`$124!tq$!$PwC3i2F1H!s3$FO4Q;Ye!vZ'M!xF$eO4!|h'kQ;MO3g02ef!s6&22g02fBS;^!#H20!#j%ClQ:1!#@H%|!#@H1:0!#@H+S;_!#@K+YO2S;`!}419!#@K'!#@e+O!#?T+S;a!#WcD!#Ay$S;b!#i~5e!~0$j!#@H7Y!#@H'!#Ao'9`!#Ao0cO4S;d!#70+f0Q;OQ!#5W2!~w+5!~w-!#N?$=!#T@M5O1S;eO2S;fO2S;!&V@%;h!#T'4:hQ;f!#Svd!#SZD!#Rzv;!&P<$;!&VfN;!&Vf+!#RaZ!#RP2!w0%!&Vt+;!&Vt%!#R@:Q!#R/a;!&Vz:!yv&;Q!y]5!#g~E!s52!#QL3!%x=+S;k!#>34l!s95m!#AE&m!wn%n!&V763O1!#A-,l!#Q>%;o!#Q>5!tE$!#z',^Q6FO1S;p!#z3%;p!sb%qO5S;r!#hb5!#3J',2raO2S;sQ!~u';c!#y|>!#Q2$!#T/+2S;u!}b7S;v!#@;0nO2S;w!#@;2QO2Q;w!#@;3n!#@;Ar!#@;'x!#@;/nO1Q;x!#Q/45!#Q/+!#vE';qO3O3S;y!#Q:&2ra!v?$!#Q6<;o!#Q6DfQ:[!#7l$:W!#7l2Y!#7l-z!#7l+ZO2S;{!wg1b!#7l+!#8-'OQ9k!#6x%S;|!#7lC!#9E%S;}!#7l4!#9H$9`O4S;~!#7o4!#Ql%]!#9;-9e!#9;,<0O4S<!&V22;!#Q<3<2f6!#Q<4vO2S<!&V2&5!#Q<5^!#Q<1]!#Pt1\!s62!#Q\6!#Q</7!{Q%Q;yf?!#iE82ra!#iA$Q4VQ;yQ;f!$95+7:!#i>,;y!#QY/;pO2S<4O2S<5Q;g!sK6;@!}G%2Q<5!#QN+;q!#QN'!sD$!#QN0<4!#QN/!sf%S<!$P-&<6Q<4!#QN+;p!#QN'<7Q!#QI$;eQ1KQ7:!#FZ&e!#QI-<!&Ww9;yQ!#QI$<!&Ww5;yQ;gQ1yQ<7!#j<V6O1S<8O2S<9O2S<:!#<z$<;!#<z7<9!#<z~!#<z~<8O2O3S<<!#<zM<<!#<zs!w0%=!#<z'<=!#<z~mQ<;!#h'E;zQ;sQ;|O4S<>Q2xQ<!&VK&!#9<,6!#ggP!#Wm:!s/$4lO1S<!$'a%S<@!#=13<!'%p3S<B!#=D%<B!x8%C!#=D3!$7y'^Q!sg$!sM$D!#=?5!t@$2O3Q4sO5S<E!#<y/!uy%!#7a4;}!#=3&3s0iO2S<F!#7d'!#7S&<0O!$8<:FQ!#=6/<G!vx5O7S<H!#=6/<CO2S<I!#=62uO2Q<I!#=62<C!#=6@!u^$O4O2S<J!#=6-!s^$<J!#=646!#=6+4zO3S<K!#='&3s0iQ!#=+@<D!#=+D^Q9]!#=+$;7!#=+1;9!#=+,<LQ;s!wS4!#<w&!#=9'OQ9a!#<'$<M!s^%N!#<zB!#>S$S<O!#<z5YQ:PQ9eO4S<P!#<z5b!#<z+!#>I&:0!#>I,<Q!#g53;u!#<w3Rf7!#<w3<HO2S<S!#<w%6!#<w5_!#<w1^!#<W1!#=/F!#<w/54!xC&<Kf@!#<x8!%~d$!#<y&<KQ<!#<Z&!&l\,<K!#<t/4eO2S<TO2S<UQ<:!sK6;@!&m%&<U!#<t+!&m%%!si'!#<t2T!#<t/!sf%S<V!#<t&VQ<T!#<t+4e!#<t+W!#<t%<8Q1K!&mm+<8!#<t/S!#<t8<KQ!#<t%R!#<t4<KQ<:Q1yQ<W!#<tU2qO1S<XO2S<YO2S<Z!#<t%[!#<t8Y!#<t~!#<t~<X!#7;$\!#<tN\!#<tt!w0$]!#<t+]!#<t~mQ!x6$!#<t<!#4U:<OQ!#9Z,!#43&<QO4S<^!#9]%!#9>,7!#SSS!#=8<!'Y4,<_!#<z4`!s95a!#=5&a!xQ%b!#=52!%dL-!sg$!sM$c!#=56_!#=5%3<O5S<d!#S05!#8`8!#=5&1iO2S<e!#8n'!#8]$Q2xQ!vV+!#}q8FQ:}O1S<fO1S<g!uU+2S<h!w,5O7S<i!#=E0bO2S<j!#=E1<GO2Q<j!#=E3b!#=EAd!#=E'k!#=E/bO1Q<k!#=E47!#SU,vO3S<l!#=E+1!#=ECc!#=EDjQ9k!#=E%`!#=E2b!#=E-m!wc3<O!$ZH4[O2S<!%pM,9_!#<[%oO!%'%D!#>v%S<p!|1/!tZ&9Q:PQ:0!tZ%q!#=O3}!#=O+!#>y&:Y!#>y+r!s^%s!#=R1<G!#=R3tf8!#=R4!z9$u!#=R%7!#=R5`!#=R1_!#=21!#=bF!#}a0S!xP&<lfA!#=R:1!#=R-lQ<Y!#=8&X!#=R+!#:5-L!'m^$<vO2S<wQ<Z!sK6;@!'@U&<w!#=R+3<!#=R'!'@I$!#=R0v!#=R/!sf%S<x!#=R&xQ<v!#=R+1s!#=R+y!#=R&XQ1K!'A2+<X!#=R/u!#=R9lQ!#=R%t!#=R5lQ<ZQ1yQ<y!#SHV7O1S<zO2S<{O2S<|!#=R%}!#=R8{!#=R~!#=R~<z!#7X$~!#=RN~!#=RtzO2S=0!#=R'=0!#=R~mQ!x6$!#SHB!#5H7!#9w&<nQ!#5&$S=1Q2xQ<s!#=R&!#9K+8!#SdM!#=C-!#=R3!$<;$O1S=2!#=:3=3!s954!#=M%=4!xL$=5!#iz5:b!#iz-!sl$!sR$6!#=R5!tE$!#iz/:rO1S=!$e`$;Q=7!sb%8O5S=9!#=p/!v<%!v]&q!$ibA!&K]$!$nY&!#7v$S=:Q;{Q!#7h$!#T5;!#=n/=;!wI5O7S=!%Ae0=5O2S=!%Ae2<hO2Q=!%Ae3=5!#=n@!ul$O4O2S=!%Ae/!s^$=>!#=n48!#jE5=8O3O3S=?!#=y+2!#=yB=6!#=yD`Q9a!#=y%{!$Sq$=@!#=|,}!$<Y,!{W3p!{W+!#=y'\O2S=A!sM'OQ9|!#=,&=BO4S=C!#=|B!#?U$S=D!#=|5bQ:PQ:Y!su%E!yE3!#U$%]!}6%!sY&9!#?K'=F!y:%!#=y0h!#=y2=Gf9!#=y3=<O2S=H!#=y%8!#=y5a!#=y1`!#=Y1!#>1F!#=y0O!xP&=?fB!#=y:2!#=y,=?Q<{!#=y&W!'XE$!#=~&=?!#=~/=7O2S=IO2S=JQ<|!sK6;@!}m%2Q=J!#=~+=8!#=~'!sD$!#=~0=I!#=~/!sf%S=K!#=~%=KQ=I!#=~+=7!#=~'=L!#=~&zQ1KQ4O!#=~&z!#=~-=H!#=~8=?Q!#=~$=G!#=~4=?Q<|Q1yQ=L!#=~U6OO1S=MO2S=NO2S=O!#=~$=P!#=~7=N!#=~~!#=~~=M!#7H$Q!#=~M=Q!#=~s!w0%R!#=~+R!#=~~mQ!x6$!#=~<!#4Z-!#3t-=:Q<nQ!#3U$S=S!#9l%!#9M,9!#TDM!#=p?!s%%:c!#=T-T!#=g4U!s95V!#=z&!&#9$=W!$$v6FQ39O1!#>#/U!#>#&X!#>#6T!#>#3cO1S=Y!#>#&Y!sb%ZO5S=[!$j_;!#9U-!#8F'!#=y'3!#=y'!#9n%S=\!#9q$=B!#P2$!w9+!$%N7<fO1S=]!v'+2S=^!w`5O7S=_!#>/0WO2S=`!#>/1=;O2Q=`!#>/3W!#>/A[!#>/'a!#>//WO1Q=a!#>/49!#>/6Z!#>/$b!#>/+3!#>/CX!#>/DeQ9_!w$%<n!#>/%c!wX,<O!#>/<=D!#>/4]O2S=!#GA'OQ:W!#=8'e!#U&D!#?`$S=f!#>+&S=g!#>/,}Q:PQ;9O!$:@/=:Q!#?H';b!#?H-hO4S=i!#=y1=;!#=y3jf:!#=y4_O2S=k!#=y%9!#=y5b!#=y1a!#=Y1!#>1F!#=y0N!xB&=bfC!#=y:3!#=y-bQ=N!#=y,N!#=y-b!#=y0YO2S=lO2S=mQ=O!sK6;@!}g%2Q=m!#=y,Z!#=y+Y!#=y4l!#=y0!sf$S=n!#=y&nQ=l!#=y,Y!#=y+o!#=y%=MQ1KQ4N!#=y%=M!#=y/k!#=y9bQ!#=y%j!#=y5bQ=OQ1yQ=o!#kMVrO1S=pO2S=qO2S=r!#=y%s!#=y8q!#=y~!#=y~=!$9?$=t!#=yNt!#=yt!w0$!'%-+=u!#=y~mQ!x6$O!$jHG!#5[$!#9c'eO4S=vQ2xQ=i!#=y&!#9?+:!$%QPF!#=y8!%-z$S=w!#=W4x!s95y!#=j&y!x9%z!#=j56N!#=e/x!#=e&{!#=e6w!#=e0b!#=]%1b!sZ%|O5S=}!#T^0v!#7w2!#7U-!#7}'!#=c'4!#=c&S=~!#7q0=h!#T^=!#=U/>0!w<5O7S>1!#=U0zO2S>2!#=U2^O2Q>2!#=U3z!#=UA}!#=U&>3!#=U/zO1Q>3!#=U4:!#=U6|O3O3S>4!#=U+4!#=UC{!#=UC:0Q9|!#=U$=A!#kY'=\O4S>5!#=G3f!#=G&S>6!#=J+^O2S>!$Pa,;7!w`&O4S>!$j-C!#>{$S>9!#=J'>!$[n,!#>~$;b!#=J4!}'';}!#>c,>!$ix4=^!#=G2><f;!#=G3>!y3$!$ix&:!#=G5c!#=G1b!#=#1!#=WF!#=G0M!x4&>4!&Pt6!'&;+!#=G&>4Q=q!#=G,M!#=G,>4!#kB0bO2S>>O2S>?Q=r!sK6;@!}Q%2Q>!$j4,=|!#kB+b!#=G3>!$j40!sf%S>@!#=G%>@Q>!$j4,1b!#=G'>A!#=G&pQ1KQ4M!#=G&p!#=G->!$j/9>4Q!#=G$>!$j/5>4Q=rQ1yQ>A!#kBVIO1S>BO2S>CO2S>D!#=G$>E!#=G7>C!#=G~!#=G~>!$:R$>F!#=GM>F!#=Gs!w0%G!#=G'>G!#=G~mQ!x6$!#=G<!#4L4!#4&-!#9[%!#4&'>;O4S>H!#9^%!#9?,;!$%nP!#=U9!s/&JO1O1S>I!s,%!%?O4>!+;84>L!#=b%>L!xT%M!#=b2!%?<'1^Q!sg$!sM$N!#=]5>!%@$%Q95O5S>!%?_6!#8g->6Q>7!#7z2!#=G'5!#=G'>P!#8e-Q2xQ!vg+!$&#8!#@`$|!uV%QO1S>RO!#=\,S!wC5O7S>T!#=\/>MO2S>U!#=\1>0O2Q>U!#=\2>M!#=\@>!%@#'>V!#=\-!s^$>V!#=\4;!#=\+9?O3S>W!#=Q+5!#=QB>N!#=QDYQ:!'a_%=d!#=Q1X!#=Q2>9!#=Q+Y!#=Q+_O2S>Z!sP'OQ;`!{V&!#SrD!#>t$S>[!#jx4!|G&}!#=%$\!#=N/!yD+<!#>g1!%?P2>0!#=N3^f<!#=N4TO2S>!%?P&;!#=N5d!#=N1c!#=-1!#=^F!#=N0L!x1&>WfE!#=N:5!#=N-WQ>C!#=/%9!%$b+>W!#=I/8iO2S>`O2S>aQ>D!sK6;@!&-_&>a!#=I+!&-_%!si'!#=I2`!#=I/!sf%S>b!#=I&bQ>`!#=I+8i!#=I+c!#=I%>!$@r$!&/K&>B!#=I/!%AE9>WQ!#=I%!%AE5>WQ>DQ1yQ>c!#=IV8O1S>dO2S>eO2S>!%A0%>g!#=I8e!#=I~!#=I~>!%@#$>h!#=INh!#=It!w0$!''5+>i!#=I~mQ>!%?4F!#57->YQ!#4q'>P!#4q-S>jQ2xQ>!%?4&!#9+,<!$%eP!#=I9!$V@$S>!$l\4>!$l\4>!$l\&>!$l\$>!$l\7q!#Sx->!$l\&>!$l\6>!$l\08V!#Sx%!&l#%>pO5S>q!#=W/!v/%!s2&!#7?9!#81'!#=]'6!#=]+r!#7[+S>s!s,%t!#S~9!#=H0u!wB5O7S>!$l}0>nO2S>!$l}2>SO2Q>!$l}3>!$l}A!ur$!#=H$!$l}/!s^$>!$l}5<!#S~5>p!#S~$!$l}'3s6!#=SC!$l~D;9Q;7!#=S$>7!#=S/!#=P3[!#jD4`O2S>z!{Z-{!#<\%O4S>{!#=PA!#>s%S>|!#=P:<O!sp%}!y71!|s'<p!|s/!#=M2S!#=M3~f=!#=M4vO2S?0!#=M%<!#=M5e!#=M1d!#=,1!#=]F!#=M0K!x'&>yfF!#=M:6!#=M-yQ>e!#Su,K!#Su-!$l[08VO2S?1O2S?2Q>f!sK6;@!}N%2Q?2!#=R+>p!#=R+V!#=R3?1!#=R0!sf$S?3!#=R%?3Q?1!#=R,V!#=R'?4!#=R&!%>~$K!#=R&!%>~/?0!#=R9!$l[&>~!#=R5yQ>fQ1yQ?4!%>~;!~p&!~Q7Q!%w+J!#7,72Q!#M-$O1S?5!#6_3?6!s957!#6r%?!$8D$?8Q!%wE-!#6L-!sd$!%>k+!sA05!#ca0_!#ca&_!s{%9O4S?:!#6g?!$|C%spO2S?;Q!#69$!#ym<>Q!u=-2S?<!#6;6!#68/?8O2S?!$8p2>uO2Q?!$8p3?8!#68@!uC$O4O2S?!$8p/!s^$?!&SW$!%w89!#4,->}Q5N!#3G5>r!#3G+S??!v%+!u]-=!u],O!%ta1!#7C,?9O3O3S?@!vy$!}+&?!&O9'DO2S?A!sB9!|f%iO2S?BO2S?CQ?A!sK37!~4$DQ?C!se6;@!%Z?%Q?DQ:8!~/&?9!#^~+_!~/47V!~/0!%[#%?E!~/'EQ7V!#^~,_!~/'!~t1!sh$::Q1D!%ui$g02gdS?F!yv%1!%uz&!+Ot%2iPp,2rag02k9Q!%c|$2S?GO2S?HQ!+P'&g02kaS?IQ19f0g02lFS?JQ19g02lkS?KO2S?LO3g02mPS?M!${]&!#Do$=!+P90^!'_b&?N!t-+Q!t%$Q?HQ!s}$f0!|^$!so9N!%A9&!%,Z$?OQ1N!sl0!t6$f0O2!ss%Q?NO2S?P!sw1i2G1z!s|$G!tm%!%'P'!sq-f0Q!s^3!uH0!s>+Q!+SL,!sS520!sS0O2!t+%!t@%?P!vV$o4!sD'!%Pt&?OO2Q!w}$!s='BQ?O!zS$Q::Q?O!s;$!uo4!sM&?!+Wh$!u53e!w64!sG4?Kg030]O!$pl%!tt%:4O3S?QQ4[!s6%!%j=%!tO2?QQ?LO3S?R!v90!+SO;!~l2?;Q!~M%S?S!~P<!#8q3!#8t-FQ:<!#844T!#84&T!#77$Ug032A!#G|&i!#7p+!sc$!#83+1!%5u2!zw%!%vu$3S?V!#7z%!t|'!ui'!#4U6!#740UO2S?W!#741?<O2Q?W!#743U!#74AV!#74'X!#74/UO1Q?XO!&/FU;bQ;!,,a%>Z!#EU@|!#EU4!}L$!#DH&>PQ<n!#Da%!#[|C!#Fr%S?Z!#ER;p!sm$?;!s<':Q!#Fh+r!#Fh-!#9'$!%OR,>!#9&5!zg/!+PX%g032mQ1Af=!&@K'!#EQ1f!#EQ1e!#E11!#EaF!&Kq/?[f>fG!#Vt~!#V]N7O!%p`'!#UpS!#Um'1K!#UUZ8!&DF$!wE+!#H-&5zQ?!+Mt$2O4!%ORxQ;]!u}'P!%s_-!%OXK!t|$Bf0!uu$!#D-%!ut%f0Q1D!%OhB!sm%Q1DQ7;O3!#;3%7;!s:$!v2$@!v2$f0!%KY%Gf1Q1!&fy$!sF%?!vR&DO4g034U!#6q+49g036<S?!#^t$:Q!s/~!s/A=!s%$gQ2]Q49f?Q3?Q2e!}9$p,2sp!,R1,>f=f<p,3s0ip!$gg$2hf;f:f9f8f7f6f5p,3s2!sC$3!s+$4!s+$5!s+$6i!,PG>4f3f2f1!,PG%!#7`40!#W',?]O3Q1g!&M2+f0!s7&!,e3'!s7'XQ1Af0O!'l?$!wY$0!wY,!s;$@!s;'FpQ9C!s;&!s>+!&Y,'!s6'!&^o%O2Q2]p,2Stp,2s!s'%O3S?^O2!s$,S?_O2i2H2m'!y5$HO2i2I2t6!s4$IO2i2J2t5!s4$JO2i2K2t!y_%KO2i2L2t!{8%LO2i2M2a7!s4$MO2i2N2a!sl%NO2i2O2a!sl%OO2i2P2a!sl%PO2i2Q2a!sl%QO2i2R2a!#6i$RO2i2S2a!#P?$SO2i2T2t!sB%TO2i2U2t!sB%UO2i2V2t!,`t$VO2i2W3ms!uI%W!#:ZD<OQ<n!#:Z$?Y!#:Z?!#9m+!+u6%?`!#:k4cO2S?a!#:k+=dQ=D!#:kH{!s|&b!#:k:=f!#:k3!tF+bO2S?c!#:x+=A!#;B%!#L}+!zs4@!zs/dg036VS?eQ!~O~!~OT!x-E!v^+>z!v^&!&PZ,jO2S?!%vg%!s;'20O2S?h!xYI!sp+hO2S?i!t0&j!xf422!&|c'>P!s\,lO2S?!&Pp'AQ?c!sh&l!y%H!sn+iO2S?!&J`%!y3:!t2,!$K=%?n!yD<21O2S?!'k[&>r!t7,kO2S?p!ss-Y!ss&q!ybBO!#F9,?]O3Q?_!#Al%H!s-&I!s-&J!s-&K!s-&L!s-&M!s-&N!s-&O!s-&P!s-&QO!~y+!~s'!~m'!~g'!~a%S?r!}@$Q!{2~!{2A!{%\Z!w4&sQ!x\'!w`+oO2S?t!ztRgO2S?u!s{&v!zt+!xi,PQ?pQ!xK'!zL9?j!z1;!{+%!yx0?h!t$'rQ?gQ?f!yMBN!yM-!#=p;!zp$!#=s~!#=sL!{?~!{?=p+01b!{4~!{49!{'\!#NS&wQ!#6/%!zN,nO2S?x!{'RfO2S?y!s{&z!{',h!{'-!z%,!{':v!{'<q!{'5t!{'-mQ?s!{'BM!{'K0!~#$!{-~!{-~!{-^p+01a!z~~!z~0!zu[=d!yx&{Q!#60%!z@,mO2S?|!zuReO2S?}!s{&~!zu,t!zu-!ys,!zu:z!zu<!#D:4?x!zu-iQ?w!zuBL!zuJ1o!}q$!v#$!zx~!zx~!zxT!&7r+!zt~!zk_A!yn%@0Q!#5p%Q?k!z^RdO2S@!%kB%@2!z^,x!z^-!y\,!z^:~!z^<s!z^5|!z^-uQ?{!z^BK!z^K!zY&+01l!z^2!x6+!ze~!ze~!ze;!z]~!zT_!#SN%S@3Q!#5O%Q?p!zT@?n!z6,|!z6-!y4,!z69@2!z6<w!z65k!z6-yQ@0!z6BJ!z6K!z1&+01k!z6;!z?,!z=~!z=~!z=0p+01]!z1p!z$R?bQ!#4`%Q?g!yoAl!yo,k!yo-!xm,!#5#9n!yo<{!yo5p!yo-}Q@3!yoBI!yoK!yj&+01j!yoDp+01f!yr~!yr~012Pp+01\!yjg!yaS`!#Xw&Q?m!yaAq!ya,p!ya-!x_,!ya:l!ya;!zA%!ya1g!ya,@1Q?b!yaBH!yaK!y\&+01i!yaHep+01d!yd~!ydxp+01[!y\^!ySSZ!#`X&Q?i!ySA!$nb'!xQ-P!xQ/!yS:q!yS<3!yS5m!yS,?aQ?`!ySBG!ySK!yN&+01h!ySHdp+01cp+01b!yV~!yVnp+01Z!yNU!yER>|!#dv&Q?u!yEAs!yE,!xC+P!xC/!yE:f!#:U;b!yE5i!yE-cQ?Z!yEBF!yEK!y@&+01g!yEH!y@%p+01ap+01`!yH~!yHdp+01Y!y@L!y7S[!#n|&Q?y!y7Aw!y7,i!y7-!x5,!y7:s!y7<`!y75u!y7-YQ>|!y7BE!y7K!y2&+01f!y7H!y2-p+01_p+01^!y:~!y:Zp+01T!y2C!y%S9!#l|&Q?}!y%A{!y%,u!y%-!x#,!y%:w!y%<Z!y%5y!y%,>zQ>[!y%BD!y%K!x|&+01e!y%H!x|4+01]!y%\p+01X!y+rp+01S!x|:!xsR=f!#jl&Q@1!xs@@0!xs,!wq+P!wq/!xs:{!xs;!yS%!xs1}!xs-ZQ>9!xsBC!xsK!xn&+01d!xsH!xn4+01\!xs`Wp+01V!xvhp+01R!xn1!xeSD!#h\&Q?a!xeA3!xe,}!xe-!wc,!#Y690!xe<[!xe4@1!xe-7!$,\%!xe>B!xeK!x`&+01c!xeH!x`4+01[!xe`Vp+01Up+01T!xh^p+01Q!x`$!xWR<p!#fH&Q?c!#83@b!xW+!wU,P!wU/!xW:3!xW<9!~>5!$3~'r!$3~-!xW<A!xWK!#J6,!xWH!xR4+01Z!xW`!xR%p+01Sp+01R!xZTf@Q6T!xF&?d!ueA!#FV-!ueG!u`4+01Y!ue`!u`-p+01Q!ue<!$7i,O3S@!$>]$!$?^'@O3S@!,a2$!$?a'!s:$6Q!$?d'@O2S@7Q!$?g'@!$?g+S@8Q!$?R'@!$?j+S@9Q!$?m-@!$?m&S@:!s9+!$?p%S@;O2S@<Q?^O2S@=O2S@>O2S@?O2S@!tK$AO2Q20!w_%O2Q@4eQ6TQ@5Q@AfC!s1$6Q@@fB!s1$7Q@?fS!s1$8Q@>f0!s1$9Q@=fR!s1$<Q?^!s/$:Q@;fKfLO4Q20!$AB+O2!{|'!s$G!#>=%?rO2eO5Q!&p<,g0370!yX8!yI-!xs],1F!xS$!w<$!//]+!-07-!//<&!//-9Q2g!'<E%!zr+1m!uy$!-s2'RQ?dO4ei2X2STpB212X!s+$Fi2Y2FR!s2$YODi2Z3sfE!s5$ZODODi2[3sfA!s7$[OD!s-YQ!&t%4!&|^$!&j/-!&|_-4eQ;Mf0O!$Lx$FOD!t$5i2\4Heqm!s6$\i2]2m!-w1$]!s+$Xi2^2WM!s2$^i2_2MU!s2$_i2`3dW!sm%`i2a3dSC!s3$ai2b9diet_hull!s9$bi2c3dHd!s3$ci2d3dH!s@%di2e3dHa!s3$e!s+$Yi2f3GO!v{%fi2g5GUAR!t7%g!t0%!s{%!st%!sm%!sf%i2h2C!&x,$hi2i2MI!s2$ii2j2HB!s2$j!up'!s+$\i2k2m!$PB$k!s+$!x<%!$Q@$_!s+$`!tBA!s+$Y!s+$!-|l$g!sVF!-{f$i!s+$!t`2!s+$!wB&!s+$!tZ~!tZ=!s-&Z!z@F2efLQ!-{o/KfJfIQ2hQ2i!-{I6f>Q1Uf=!~%>!-yi$f9!#7j%2!-7:+R!{C0i2l4SPH!xT%lpB0!vR$0!vR$0!vR$0!uP$0!v$$0!ye$m2FC!s2$!'%,$Yi2n3x3!$M/$ni2o3x3!$M-$oi2p3x29!s3$pi2q3x28!s3$qi2r3x2!#;m$ri2s3x2!sZ%si2t3x1!sZ%ti2u3x1!sZ%ui2v3x1!$OW$vi2w3x1!$OV$wi2x3x1!$OU$xi2y3x1!$OT$yi2z3x1!$OS$zi2{3x1!tC%{i2|3x1!u+%|i2}3x1!tP%}i2~2x!t5%~i302x!t4$30i312x!t3$31i322!/+'$32i332w!t>$33i342w!t=$34i352w!t<$35i362w!sV%6i372j!t:$3!t4%ko").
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
              F (Z_to_bv 64 0xc20a8) fc None m1 (seg_rom asegs)).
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
        sysret_fast 0xc20a0%Z;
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
                F (Z_to_bv 64 0xc1f88) fc None m (seg_rom asegs)).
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
        sysret_fast 0xc2018%Z;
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
                F (Z_to_bv 64 0xc1f88) fc None m (seg_rom asegs)).
  Proof.
    intros until canary. intros FC BUFB SRC -> -> -> FD ST LO GLO SSP MI Fp0 FPLO FSEP1 FSEP2 B0 BS0 BUFLE BShi S0 Shi SEPS SEPB RSTK RFP RB RS RIMG SP47 B47 S47.
    eapply stdio_write_body; eassumption.
  Qed.
End StdioWrite.
End CANSEC1.
