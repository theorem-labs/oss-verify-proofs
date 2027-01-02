(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import Tac. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Arr Bytes.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import StrFun.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_memcpy () := KReplay.lz_vm "#$3qI47Corelib4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K!si+7Numbers7BinNums1N02!sD=8positive!sKI3C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only3Lib4Step8rw_cellsC:!t0q4UnpW3Lib5Image5psegsC!vp@;bv_unsignedK!wbA2I!v/v5Cells4cell00K!t/~ell05C56Stdlib6ZArith6BinInt1Z6to_nat!uxB1!y%w3Mem8bytes_at!t/{7mem_inv!t-w5Frame:munch_refl!~B=prod00I!}w=Z!~=/!sd81!x2<3add!uV}5!uV$!v^~wmono!v^$!u;~!t3$!y{xArrAu8arr_of_!#57'!t8z5!t8$!t+s4Spec6StrFun8copied_0C!zM15Logic8eq_ind_r!{Q<3nat!{P/!sc-2eq0!s}3!s_,6lengthC4!{L&9micromega;ZifyClasses;rew_iff_rev!{w=max!#;s=Z!|Z>6of_nat!tTB5mkrel!v@87iff_sym!t034Znat5Nat2Z7inj_iff!t3Eapp!sK68ZifyInst@!t{%_!#7j$_eqK!w=;1!t:B7!vu&!u+>9is_nonneg!v[<2le!sB<8max_spec!y19or!yK:3and00!tA>t!sB<>pow_po!u,'!y$@2!yc=pow!th84True!ti>:pow!tI&I!wD5:ZM!wO,!s_$!~#$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!vd@3!t6K2K!#3F?!sEB1!vBN!sR76VarMap1t!u#8!sD,2!sD@1I!sD?!x675Tauto8GFormula08I!vMC7!sQ'0C!su;5eKind!#?a<uni!t\?4kind!vD8!t|34K!t|L1!y]>5PExpr!zzF3Op2!z-/!uO8!sF=6option02!vX<8B!t~&C!ye@CZ!sT$Checker_sou!w5?bool!#CR>!sF$1!t@A=!t@0C!y}<4find!#>K~B!#@^&_CB_!#=6%!t=~6!#?b$!t1s6Common8PropExec6v_andi!#P-@9bv_!#P+2!#S:<1K!#TmC1!t>ADZ_to_bv_obligation_!sYB7!sY&!#9x;4landC4ELinuxProcessSemantics5Riscv3Sem5alu64K!sN@5Instr5aluop0:!szA7Prelude4sext!x;~!x;$8alu!x=%!#HAu8StepFast;sf_evt_step!#Wcw1P8F_memcpy;!s,%_post!#M$|3mkR!wb~!wb$7seg_rom!yqHinstr08!uhw6MState2MSK!zwItree02!sSO!#9~D1I!sHC0!|e;?!s<2>!tO$!sE+:fetch_word!#9nA2!t0Z8is_ecallI!x8M0!#3'ADecodeC:d!s-$_any!}x~st8sf_congTK!uyY>machine_result01I!snY=!sn'stat!#J]>6modul!#WZw4Exec3evt!}ON5!sRG;branch_cond01!#8tH6bv_eqb!xk~!xk,1!#;SD2w0!#<d@6bv_!#_Wy!t~+<sf_!vi&pc!#QP<eqb!#W&76!#ZD$!tqw7ZBridgeBinr64!#j`'_lit!t=~e:zr_mod_any!#G559SatDivModCZ!sM$!#S|$!#UN'!#LIC5!#KvD1!#KvH5!sMI3!t?E7!~x=eqb_eq!#GM~!#GM&d!#B6x4Step@!#Fp&lit_self!ug<7add_0_r!#EyM1!#EN~!#EN+ddi!#5nS2!#d1;4neg!~095proj!#PD+4Bool!s'$=negb_true!#b0$!sb63no!#^b<7eqb_neqC;!#FS~p!sz'6mc_71c!#c-73and!#spx!#Fp$7outside!~nF3!#6U;sym!#Ex}C!{y'!#z;,!#8M<sub!xF=sub_0_r!yI6>!yI$fals!yJ%!xh~!xh3ec!v[s!#V=/land_3!{1~!{154!#5u{D!#<J'!y''add!uR~!uR36e4C3!#A?$7tactics<f_equal_help!#:`D4!z\=div_mo!{B>mul!sC=di!#XB<=mod_pos_b!#`6?:comparison!#`<=!sL/2!#4c7!#ls$!#4dw9LiaTuning9zify_don!#4jF7!#nk75False!#g-7!w|23".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.  (* [comment removed for export] *)
Open Scope bv_scope.

Definition memcpy_entry := 0x27894%Z.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition memcpy_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (a0 a1 a2 : word) (src : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(bv_unsigned a0, bv_unsigned a0 + bv_unsigned a2)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ rw_cells psegs m' (bv_unsigned a0) [CB (Z.to_nat (bv_unsigned a2)) src]
    /\ bytes_at psegs m' (bv_unsigned a1) src.

Section Proofs.
  Variables (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (src : list byte).
  Notation S := (bv_unsigned a1).
  Notation D := (bv_unsigned a0).
  Notation n := (bv_unsigned a2).
  Notation W := [(bv_unsigned a0, bv_unsigned a0 + bv_unsigned a2)]%Z.
  Hypothesis LEN : length src = Z.to_nat n.
  Hypothesis AB : (0 <= S /\ S + n <= 2^64 /\ 0 <= D /\ D + n <= 2^64 /\ 0 <= n < 2^64)%Z.
  Hypothesis SEP : (S + n <= D \/ D + n <= S)%Z.

  Notation POST := (memcpy_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 src m).
  (* [comment removed for export] *)
  Notation ST pc mm x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 :=
    (MS (mkR ra sp gp tp x5 x6 x7 s0 s1 a0 x11 x12 x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None mm (seg_rom psegs)).

  (* [comment removed for export] *)
  Definition INV (m1 : word -> option byte) (bs : list byte) (P : Z) : Prop :=
    bytes_at psegs m1 S src /\ u8arr psegs m1 D bs /\ copied src bs (Z.to_nat P) /\
    mem_inv psegs m1 /\ munch W m m1 /\ wmono psegs m m1.

  Ltac open_inv H := destruct H as (SRC & DST & CP & MI & MU & WM).
  Ltac inv_tac :=
    lazymatch goal with
    | |- INV _ _ _ => split; [eassumption | split; [eassumption | split; [ | repeat split; eassumption ]]];
        lazymatch goal with CP : copied _ _ (Z.to_nat ?P) |- copied _ _ (Z.to_nat ?P') =>
          first [ exact CP | replace (Z.to_nat P') with (Z.to_nat P) by lia; exact CP ] end
    end.

  (* [comment removed for export] *)
  Ltac fin :=
    lazymatch goal with
    | DST : u8arr _ ?m1 _ ?bs, CP : copied _ ?bs (Z.to_nat ?P) |- _ =>
        let E := fresh "E" in
        pose proof (copied_all _ _ _ CP ltac:(lia)) as E; rewrite E in DST; clear E CP;
        apply rw_cells_of_u8arr in DST; rewrite LEN in DST
    end;
    finish2.

  (* [comment removed for export] *)
  Tactic Notation "use" uconstr(L) :=
    eapply L; first [ inv_tac | idtac ]; try (f_equal; lia); try lia;
    try (rewrite ?unsigned_lit by lia; Z.div_mod_to_equations; lia);
    try (rewrite ?Z.add_0_r, ?Z.sub_0_r; symmetry; apply Z_to_bv_bv_unsigned).

  (* [comment removed for export] *)
  Lemma mc_a8c : forall m1 bs (P : Z) (r : word) xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (P + bv_unsigned r mod 4 = n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x27c54 m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P r xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28 I HP Hr -> ->; open_inv I.
    pose proof (bv_unsigned_in_range 64 r) as Rr. unfold bv_modulus in Rr. cbn in Rr.
    zstep. rewrite land_bit_2 by lia.
    zstep. if_cases K2; zify_cond K2.
    - (* [comment removed for export] *)
      destruct (Z.ltb_spec0 (bv_unsigned r mod 4) 2) as [Hl4|Hl4]; [exfalso; cbn in K2; lia|]; apply (proj1 (Z.nlt_ge _ _)) in Hl4.
      window P 2%nat HW.
      ld1 HW 0%nat. ld1 HW 1%nat. zstep. zstep.
      st1 HW 0%nat. st1 HW 1%nat.
      zstep. zstep. rewrite land_1.
      zstep. if_cases K1; zify_cond K1.
      + zstep. fin.
      + window (P + 2)%Z 1%nat HW1.
        ld1 HW1 0%nat. st1 HW1 0%nat. zstep. fin.
    - destruct (Z.ltb_spec0 (bv_unsigned r mod 4) 2) as [Hl4|Hl4]; [|exfalso; cbn in K2; lia].
      zstep. rewrite land_1.
      zstep. if_cases K1; zify_cond K1.
      + window P 1%nat HW. ld1 HW 0%nat. st1 HW 0%nat. zstep. fin.
      + zstep. fin.
  Qed.

  (* [comment removed for export] *)
  Lemma mc_a60 : forall m1 bs (P : Z) (r : word) xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (P + 4 + bv_unsigned r mod 4 = n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x27c28 m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P r xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28 I HP Hr -> ->; open_inv I.
    pose proof (bv_unsigned_in_range 64 r) as Rr. unfold bv_modulus in Rr. cbn in Rr.
    window P 4%nat HW.
    ld1 HW 0%nat. ld1 HW 1%nat. ld1 HW 2%nat. ld1 HW 3%nat. zstep. zstep.
    st1 HW 0%nat. st1 HW 1%nat. st1 HW 2%nat. st1 HW 3%nat. zstep.
    use (mc_a8c _ _ (P + 4)%Z).
  Qed.

  (* [comment removed for export] *)
  Lemma mc_a58 : forall m1 bs (P : Z) (r : word) xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (P + bv_unsigned r mod 8 = n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x27c20 m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P r xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28 I HP Hr -> ->; open_inv I.
    pose proof (bv_unsigned_in_range 64 r) as Rr. unfold bv_modulus in Rr. cbn in Rr.
    zstep. rewrite land_bit_4 by lia.
    zstep. if_cases K; zify_cond K; destruct (Z.ltb_spec0 (bv_unsigned r mod 8) 4) as [Hl|Hl]; try (exfalso; cbn in K; lia); try (lazymatch type of Hl with not _ => apply (proj1 (Z.nlt_ge _ _)) in Hl end).
    - use (mc_a8c m1 bs P).
    - use (mc_a60 m1 bs P).
  Qed.

  (* [comment removed for export] *)
  Lemma mc_a0c : forall m1 bs (P : Z) (r : word) xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (P + 8 + bv_unsigned r mod 8 = n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x27bd4 m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P r xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28 I HP Hr -> ->; open_inv I.
    pose proof (bv_unsigned_in_range 64 r) as Rr. unfold bv_modulus in Rr. cbn in Rr.
    window P 8%nat HW.
    ld1 HW 0%nat. ld1 HW 1%nat. ld1 HW 2%nat. ld1 HW 3%nat. ld1 HW 4%nat. ld1 HW 5%nat. ld1 HW 6%nat. ld1 HW 7%nat.
    zstep.
    st1 HW 0%nat. st1 HW 1%nat. st1 HW 2%nat. st1 HW 3%nat. zstep.
    st1 HW 4%nat. st1 HW 5%nat. st1 HW 6%nat. st1 HW 7%nat. zstep.
    use (mc_a58 _ _ (P + 8)%Z).
  Qed.

  (* [comment removed for export] *)
  Lemma mc_734 : forall m1 bs (P : Z) (r : word) xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (P + bv_unsigned r mod 8 = n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x278fc m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P r xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28 I HP Hr -> ->; open_inv I.
    pose proof (bv_unsigned_in_range 64 r) as Rr. unfold bv_modulus in Rr. cbn in Rr.
    zstep. rewrite land_bit_4 by lia.
    zstep. if_cases K; zify_cond K; destruct (Z.ltb_spec0 (bv_unsigned r mod 8) 4) as [Hl|Hl]; try (exfalso; cbn in K; lia); try (lazymatch type of Hl with not _ => apply (proj1 (Z.nlt_ge _ _)) in Hl end).
    - use (mc_a60 m1 bs P).
    - zstep. use (mc_a8c m1 bs P).
  Qed.

  (* [comment removed for export] *)
  Lemma mc_a04 : forall m1 bs (P : Z) (r : word) xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (P + bv_unsigned r mod 16 = n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x27bcc m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P r xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28 I HP Hr -> ->; open_inv I.
    pose proof (bv_unsigned_in_range 64 r) as Rr. unfold bv_modulus in Rr. cbn in Rr.
    zstep. rewrite land_bit_8 by lia.
    zstep. if_cases K; zify_cond K; destruct (Z.ltb_spec0 (bv_unsigned r mod 16) 8) as [Hl|Hl]; try (exfalso; cbn in K; lia); try (lazymatch type of Hl with not _ => apply (proj1 (Z.nlt_ge _ _)) in Hl end).
    - use (mc_734 m1 bs P).
    - use (mc_a0c m1 bs P).
  Qed.

  (* [comment removed for export] *)
  Lemma mc_72c : forall m1 bs (P : Z) (r : word) xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (P + bv_unsigned r mod 16 = n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x278f4 m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P r xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28 I HP Hr -> ->; open_inv I.
    pose proof (bv_unsigned_in_range 64 r) as Rr. unfold bv_modulus in Rr. cbn in Rr.
    zstep. rewrite land_bit_8 by lia.
    zstep. if_cases K; zify_cond K; destruct (Z.ltb_spec0 (bv_unsigned r mod 16) 8) as [Hl|Hl]; try (exfalso; cbn in K; lia); try (lazymatch type of Hl with not _ => apply (proj1 (Z.nlt_ge _ _)) in Hl end).
    - use (mc_a0c m1 bs P).
    - use (mc_734 m1 bs P).
  Qed.

  (* [comment removed for export] *)
  Lemma mc_978 : forall m1 bs (P : Z) (r : word) xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (P + 16 + bv_unsigned r mod 16 = n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x27b40 m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P r xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28 I HP Hr -> ->; open_inv I.
    pose proof (bv_unsigned_in_range 64 r) as Rr. unfold bv_modulus in Rr. cbn in Rr.
    window P 16%nat HW.
    ld1 HW 0%nat. ld1 HW 1%nat. ld1 HW 2%nat. ld1 HW 3%nat. ld1 HW 4%nat. ld1 HW 5%nat. ld1 HW 6%nat. ld1 HW 7%nat.
    st1 HW 0%nat. st1 HW 1%nat. st1 HW 2%nat. st1 HW 3%nat.
    ld1 HW 8%nat. ld1 HW 9%nat. ld1 HW 10%nat. ld1 HW 11%nat.
    st1 HW 4%nat. st1 HW 5%nat. st1 HW 6%nat. st1 HW 7%nat.
    ld1 HW 12%nat. ld1 HW 13%nat. ld1 HW 14%nat. ld1 HW 15%nat.
    zstep.
    st1 HW 8%nat. st1 HW 9%nat. st1 HW 10%nat. st1 HW 11%nat.
    zstep.
    st1 HW 12%nat. st1 HW 13%nat. st1 HW 14%nat. st1 HW 15%nat.
    zstep.
    use (mc_a04 _ _ (P + 16)%Z).
  Qed.

  (* [comment removed for export] *)

  (* [comment removed for export] *)
  Lemma mc_848 : forall m1 bs (P : Z) (r : word) xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (P + bv_unsigned r mod 8 = n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x27a10 m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P r xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28 I HP Hr -> ->; open_inv I.
    pose proof (bv_unsigned_in_range 64 r) as Rr. unfold bv_modulus in Rr. cbn in Rr.
    zstep. rewrite land_bit_4 by lia.
    zstep. if_cases K; zify_cond K; destruct (Z.ltb_spec0 (bv_unsigned r mod 8) 4) as [Hl|Hl]; try (exfalso; cbn in K; lia); try (lazymatch type of Hl with not _ => apply (proj1 (Z.nlt_ge _ _)) in Hl end).
    - use (mc_a8c m1 bs P).
    - window P 4%nat HW. ld4 HW 0%nat q0. zstep. st4 HW 0%nat. zstep. zstep.
      use (mc_a8c _ _ (P + 4)%Z).
  Qed.

  (* [comment removed for export] *)
  Lemma mc_828 : forall m1 bs (P r : Z) xa1 xa2 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (P + r = n)%Z -> (0 <= r < 16)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa2 = Z_to_bv 64 r -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x279f0 m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P r xa1 xa2 xa3 x5 x6 x7 x14 x15 x16 x17 x28 I HP Hr Rr -> -> ->; open_inv I.
    zstep. zstep. if_cases K8; zify_cond K8.
    - use (mc_848 m1 bs P (Z_to_bv 64 r)).
    - window P 8%nat HW. ld4 HW 0%nat q0. ld4 HW 4%nat q1. st4 HW 0%nat. st4 HW 4%nat. zstep. zstep.
      use (mc_848 _ _ (P + 8)%Z (Z_to_bv 64 r)).
  Qed.

  (* [comment removed for export] *)
  Lemma mc_7f8 : forall (K : nat) m1 bs (P : Z) xa1 xa2 xa3 x5 x6 x7 x15 x16 x17 x28,
    Z.to_nat (n - P) = K -> INV m1 bs P -> (0 <= P)%Z -> (16 <= n - P)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x279c0 m1 x5 x6 x7 xa1 xa2 xa3 (Z_to_bv 64 15) x15 x16 x17 x28).
  Proof using AB LEN SEP.
    induction K as [K IH] using lt_wf_ind;
      intros m1 bs P xa1 xa2 xa3 x5 x6 x7 x15 x16 x17 x28 HK I HP Hr -> -> ->; open_inv I.
    window P 16%nat HW.
    ld4 HW 0%nat q0. ld4 HW 4%nat q1. ld4 HW 8%nat q2. ld4 HW 12%nat q3.
    zstep. zstep.
    st4 HW 0%nat. st4 HW 4%nat. st4 HW 8%nat. st4 HW 12%nat.
    zstep. zstep. if_cases Kl; zify_cond Kl.
    - use (IH (Z.to_nat (n - (P + 16))) ltac:(lia) _ _ (P + 16)%Z).
    - use (mc_828 _ _ (P + 16)%Z (n - (P + 16))%Z).
  Qed.

  (* [comment removed for export] *)
  Lemma mc_7ec : forall m1 bs (P : Z) xa1 xa2 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P <= n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x279b4 m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P xa1 xa2 xa3 x5 x6 x7 x14 x15 x16 x17 x28 I HP -> -> ->; open_inv I.
    zstep. zstep. if_cases K16; zify_cond K16.
    - use (mc_828 m1 bs P (n - P)%Z).
    - zstep. use (mc_7f8 (Z.to_nat (n - P)) m1 bs P).
  Qed.

  (* [comment removed for export] *)
  Notation LW w := (sext 64 (bv_extract 0 32 (le_bytes_to_word w))).

  (* [comment removed for export] *)
  Lemma mc_770 : forall (K : nat) m1 bs (P : Z) (w : list byte) xa1 xa2 xa3 x5 x6 x7 x16 x17 x28,
    Z.to_nat (n - P) = K -> INV m1 bs P -> (2 <= P)%Z -> (18 <= n - P)%Z ->
    w = firstn 4 (skipn (Z.to_nat (P - 2)) src) ->
    xa1 = Z_to_bv 64 (S + P + 14) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x27938 m1 x5 x6 x7 xa1 xa2 xa3 (LW w) (Z_to_bv 64 17) x16 x17 x28).
  Proof using AB LEN SEP.
    induction K as [K IH] using lt_wf_ind;
      intros m1 bs P w xa1 xa2 xa3 x5 x6 x7 x16 x17 x28 HK I HP Hr Hw -> -> ->; open_inv I.
    window (P - 2)%Z 20%nat HW.
    pose proof (window_sub src _ (P - 2)%Z 20 0 4 (P - 2)%Z HW ltac:(lia) ltac:(lia) ltac:(lia)) as Ew.
    cbn [firstn skipn] in Ew. rewrite <- Hw in Ew. clear Hw.
    assert (Lw : length w = 4%nat) by (rewrite Ew; reflexivity).
    zstep.
    ld4 HW 4%nat q1. ld4 HW 8%nat q2. ld4 HW 12%nat q3. ld4 HW 16%nat q4.
    do 11 zstep. zstep.
    st HW 2%nat 4%nat ltac:(by_le 16%Z). st HW 6%nat 4%nat ltac:(by_le 16%Z).
    st HW 10%nat 4%nat ltac:(by_le 16%Z). st HW 14%nat 4%nat ltac:(by_le 16%Z).
    zstep. zstep. zstep. if_cases Kl; zify_cond Kl.
    - use (IH (Z.to_nat (n - (P + 16))) ltac:(lia) _ _ (P + 16)%Z q4). by_win HW 16%nat.
    - zstep. zstep. zstep. if_cases K16; zify_cond K16.
      + use (mc_72c _ _ (P + 16)%Z).
      + zstep. use (mc_978 _ _ (P + 16)%Z).
  Qed.

  (* [comment removed for export] *)
  Lemma mc_754 : forall m1 bs (P : Z) (w : list byte) xa1 xa2 xa3 x5 x6 x7 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (32 <= n - P)%Z ->
    w = firstn 4 (skipn (Z.to_nat P) src) ->
    xa1 = Z_to_bv 64 (S + P) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x2791c m1 x5 x6 x7 xa1 xa2 xa3 (LW w) x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P w xa1 xa2 xa3 x5 x6 x7 x15 x16 x17 x28 I HP Hr Hw -> -> ->; open_inv I.
    window P 4%nat HW.
    pose proof (window_sub src _ P 4 0 4 P HW ltac:(lia) ltac:(lia) ltac:(lia)) as Ew.
    cbn [firstn skipn] in Ew. rewrite <- Hw in Ew. clear Hw.
    assert (Lw : length w = 4%nat) by (rewrite Ew; reflexivity).
    zstep. zstep.
    st HW 0%nat 1%nat ltac:(by_le 0%Z). st HW 1%nat 1%nat ltac:(by_le 0%Z).
    zstep. zstep. zstep.
    use (mc_770 (Z.to_nat (n - (P + 2))) _ _ (P + 2)%Z w). by_win HW 0%nat.
  Qed.

  (* [comment removed for export] *)
  Lemma mc_878 : forall (K : nat) m1 bs (P : Z) (w : list byte) xa1 xa2 xa3 x5 x6 x7 x16 x17 x28,
    Z.to_nat (n - P) = K -> INV m1 bs P -> (1 <= P)%Z -> (19 <= n - P)%Z ->
    w = firstn 4 (skipn (Z.to_nat (P - 1)) src) ->
    xa1 = Z_to_bv 64 (S + P + 15) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x27a40 m1 x5 x6 x7 xa1 xa2 xa3 (LW w) (Z_to_bv 64 18) x16 x17 x28).
  Proof using AB LEN SEP.
    induction K as [K IH] using lt_wf_ind;
      intros m1 bs P w xa1 xa2 xa3 x5 x6 x7 x16 x17 x28 HK I HP Hr Hw -> -> ->; open_inv I.
    window (P - 1)%Z 20%nat HW.
    pose proof (window_sub src _ (P - 1)%Z 20 0 4 (P - 1)%Z HW ltac:(lia) ltac:(lia) ltac:(lia)) as Ew.
    cbn [firstn skipn] in Ew. rewrite <- Hw in Ew. clear Hw.
    assert (Lw : length w = 4%nat) by (rewrite Ew; reflexivity).
    zstep.
    ld4 HW 4%nat q1. ld4 HW 8%nat q2. ld4 HW 12%nat q3. ld4 HW 16%nat q4.
    do 11 zstep. zstep.
    st HW 1%nat 4%nat ltac:(by_le 24%Z). st HW 5%nat 4%nat ltac:(by_le 24%Z).
    st HW 9%nat 4%nat ltac:(by_le 24%Z). st HW 13%nat 4%nat ltac:(by_le 24%Z).
    zstep. zstep. zstep. if_cases Kl; zify_cond Kl.
    - use (IH (Z.to_nat (n - (P + 16))) ltac:(lia) _ _ (P + 16)%Z q4). by_win HW 16%nat.
    - zstep. zstep. zstep. if_cases K16; zify_cond K16.
      + use (mc_72c _ _ (P + 16)%Z).
      + zstep. use (mc_978 _ _ (P + 16)%Z).
  Qed.

  (* [comment removed for export] *)
  Lemma mc_864 : forall m1 bs (P : Z) (w : list byte) xa1 xa2 xa3 x5 x6 x7 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (32 <= n - P)%Z ->
    w = firstn 4 (skipn (Z.to_nat P) src) ->
    xa1 = Z_to_bv 64 (S + P) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x27a2c m1 x5 x6 x7 xa1 xa2 xa3 (LW w) x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P w xa1 xa2 xa3 x5 x6 x7 x15 x16 x17 x28 I HP Hr Hw -> -> ->; open_inv I.
    window P 4%nat HW.
    pose proof (window_sub src _ P 4 0 4 P HW ltac:(lia) ltac:(lia) ltac:(lia)) as Ew.
    cbn [firstn skipn] in Ew. rewrite <- Hw in Ew. clear Hw.
    assert (Lw : length w = 4%nat) by (rewrite Ew; reflexivity).
    st HW 0%nat 1%nat ltac:(by_le 0%Z).
    zstep. zstep. zstep. zstep.
    use (mc_878 (Z.to_nat (n - (P + 1))) _ _ (P + 1)%Z w). by_win HW 0%nat.
  Qed.

  (* [comment removed for export] *)
  Lemma mc_90c : forall (K : nat) m1 bs (P : Z) (w : list byte) xa1 xa2 xa3 x5 x6 x7 x16 x17 x28,
    Z.to_nat (n - P) = K -> INV m1 bs P -> (3 <= P)%Z -> (17 <= n - P)%Z ->
    w = firstn 4 (skipn (Z.to_nat (P - 3)) src) ->
    xa1 = Z_to_bv 64 (S + P + 13) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x27ad4 m1 x5 x6 x7 xa1 xa2 xa3 (LW w) (Z_to_bv 64 16) x16 x17 x28).
  Proof using AB LEN SEP.
    induction K as [K IH] using lt_wf_ind;
      intros m1 bs P w xa1 xa2 xa3 x5 x6 x7 x16 x17 x28 HK I HP Hr Hw -> -> ->; open_inv I.
    window (P - 3)%Z 20%nat HW.
    pose proof (window_sub src _ (P - 3)%Z 20 0 4 (P - 3)%Z HW ltac:(lia) ltac:(lia) ltac:(lia)) as Ew.
    cbn [firstn skipn] in Ew. rewrite <- Hw in Ew. clear Hw.
    assert (Lw : length w = 4%nat) by (rewrite Ew; reflexivity).
    zstep.
    ld4 HW 4%nat q1. ld4 HW 8%nat q2. ld4 HW 12%nat q3. ld4 HW 16%nat q4.
    do 11 zstep. zstep.
    st HW 3%nat 4%nat ltac:(by_le 8%Z). st HW 7%nat 4%nat ltac:(by_le 8%Z).
    st HW 11%nat 4%nat ltac:(by_le 8%Z). st HW 15%nat 4%nat ltac:(by_le 8%Z).
    zstep. zstep. zstep. if_cases Kl; zify_cond Kl.
    - use (IH (Z.to_nat (n - (P + 16))) ltac:(lia) _ _ (P + 16)%Z q4). by_win HW 16%nat.
    - zstep. zstep. zstep. if_cases K16; zify_cond K16.
      + use (mc_72c _ _ (P + 16)%Z).
      + use (mc_978 _ _ (P + 16)%Z).
  Qed.

  (* [comment removed for export] *)
  Lemma mc_8e8 : forall m1 bs (P : Z) (w : list byte) xa1 xa2 xa3 x5 x6 x7 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (32 <= n - P)%Z ->
    w = firstn 4 (skipn (Z.to_nat P) src) ->
    xa1 = Z_to_bv 64 (S + P) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x27ab0 m1 x5 x6 x7 xa1 xa2 xa3 (LW w) x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P w xa1 xa2 xa3 x5 x6 x7 x15 x16 x17 x28 I HP Hr Hw -> -> ->; open_inv I.
    window P 4%nat HW.
    pose proof (window_sub src _ P 4 0 4 P HW ltac:(lia) ltac:(lia) ltac:(lia)) as Ew.
    cbn [firstn skipn] in Ew. rewrite <- Hw in Ew. clear Hw.
    assert (Lw : length w = 4%nat) by (rewrite Ew; reflexivity).
    zstep. zstep. zstep.
    st HW 0%nat 1%nat ltac:(by_le 0%Z). st HW 1%nat 1%nat ltac:(by_le 0%Z). st HW 2%nat 1%nat ltac:(by_le 0%Z).
    zstep. zstep. zstep.
    use (mc_90c (Z.to_nat (n - (P + 3))) _ _ (P + 3)%Z w). by_win HW 0%nat.
  Qed.

  (* [comment removed for export] *)
  Lemma mc_740 : forall m1 bs (P : Z) xa1 xa2 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (32 <= n - P)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x27908 m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P xa1 xa2 xa3 x5 x6 x7 x14 x15 x16 x17 x28 I HP Hr -> -> ->; open_inv I.
    window P 4%nat HW. ld4 HW 0%nat q0.
    zstep. zstep. if_cases K3; zify_cond K3.
    - use (mc_864 m1 bs P q0). by_win HW 0%nat.
    - zstep. zstep. if_cases K2; zify_cond K2.
      + use (mc_8e8 m1 bs P q0). by_win HW 0%nat.
      + use (mc_754 m1 bs P q0). by_win HW 0%nat.
  Qed.

  (* [comment removed for export] *)
  Lemma mc_71c : forall m1 bs (P : Z) xa1 xa2 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P <= n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x278e4 m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P xa1 xa2 xa3 x5 x6 x7 x14 x15 x16 x17 x28 I HP -> -> ->; open_inv I.
    zstep. zstep. if_cases K32; zify_cond K32.
    - use (mc_740 m1 bs P).
    - zstep. zstep. if_cases K16; zify_cond K16.
      + use (mc_978 m1 bs P).
      + use (mc_72c m1 bs P).
  Qed.

  (* [comment removed for export] *)
  Lemma mc_714 : forall m1 bs (P : Z) xa1 xa2 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P <= n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x278dc m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P xa1 xa2 xa3 x5 x6 x7 x14 x15 x16 x17 x28 I HP -> -> ->; open_inv I.
    zstep. zstep. if_cases Kal; zify_cond Kal.
    - use (mc_7ec m1 bs P).
    - use (mc_71c m1 bs P).
  Qed.

  (* [comment removed for export] *)
  Lemma mc_6e4 : forall (K : nat) m1 bs (P : Z) xa1 xa2 xa3 xa4 x5 x6 x7 x16 x17 x28,
    Z.to_nat (n - P) = K -> INV m1 bs P -> (0 <= P < n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    xa4 = Z_to_bv 64 (S + P + 1) ->
    evt psegs POST (ST 0x278ac m1 x5 x6 x7 xa1 xa2 xa3 xa4 (Z_to_bv 64 1) x16 x17 x28).
  Proof using AB LEN SEP.
    induction K as [K IH] using lt_wf_ind;
      intros m1 bs P xa1 xa2 xa3 xa4 x5 x6 x7 x16 x17 x28 HK I HP -> -> -> ->; open_inv I.
    window P 1%nat HW.
    ld1 HW 0%nat. zstep. zstep. zstep. rewrite land_3.
    st1 HW 0%nat. zstep. zstep. zstep. if_cases Kal; zify_cond Kal.
    - use (mc_714 _ _ (P + 1)%Z).
    - zstep. zstep. if_cases K1; zify_cond K1.
      + use (IH (Z.to_nat (n - (P + 1))) ltac:(lia) _ _ (P + 1)%Z).
      + zstep. use (mc_714 _ _ (P + 1)%Z).
  Qed.

  (* [comment removed for export] *)
  Lemma memcpy_body : forall junk,
    rw_cells psegs m D [CB (Z.to_nat n) junk] -> bytes_at psegs m S src -> mem_inv psegs m ->
    evt psegs POST (ST 0x27894 m t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3).
  Proof using AB LEN SEP.
    ltac2:(KReplay.run1z (kr_t_F_memcpy ()) [] "#%>@p%1p%2p%3p%4p%5p%6p'2g0000S10g000PS11g0013S12g001QS13Q!s%$g0026S14O1O1S15O1S16!s2%7O1g002[g004=S18p,1mg005bS19Q12Q!sh'Q!sW':O1S1;O1S1<p,2a0O2S1=g006LS1>g006lS1?g008Mg009nS1@Q19Q!sS%2O2S1AO1S1Bf0O2g00:NS1CQ1?O1O3O4g00:nQ!tS%!s\,1O2S1Dp,3srcO4S1Eg00<O!sM&O2S1Fg00=oQ!tM$?TS1Gg00@4S1HQ1HO2S1Ig00@RS1JQ!s9$Q!t~$A2S1KQ1=Q1AO2S1LO4Q1CQ1IO1O3S1M!t&%g00AOQ!s4%!s8$3S1Ng00Bo!tM+g00DT!s4&!sI'Og00F4!u?+=Q1Bf5f4O6g00G^S1P!sA,f5!um$I<!uV%f6g00JaS1Qg00K?S1RQ1BQ1Rg00K^S1SQ1Rf0g00L8S1TQ17!v4&2S1UO3i201npB012!sI$XQ!sV$!sg$UO3!s4$Hg00MCS1Vg00M`S1W!uu&Xg00N>S1YQ1UO1S1ZO3g00N^S1[!si$H!sr%O1Q1Y!so%O1!s?$Rg00OC!s9%Q1Yf1!sI$f0O1!t@&Rf1f0!st$O`!s1$2O3i211y!tw$1i221x!s1$2S1\!tz$Xg00PC!sv$R!wx'@Q1Hf0!sN%!tQ$HQ1VQ1Wf0O2!sd']g00PhQ1AQ1Ag00QUS1^!sO$AO2O<S1_Q1UQ1ZQ!s<&ZO2S1`O<g00Qo!vI'UQ1B!vI'!sR$XO3S1aQ!u}@\!t#'`!u6$]Q1AO1Q1_O<p,3LENO4S1bQ1ag00RV!w#&cg00S;S1dQ1W!tZ&eg00SWQ!wZ+fg00T9g00TSS1gg00TnS1h!sF,i!tu'XQ1AO3O2Q1gQ1d!uw$WO2!sD-WO3O!}2$j!s5$Hg00UJg00V2S1k!~;$!~x&lQ1kQ!~<%!|h$nQ!t?&lO2Q!tz&mO2!s<%g00VPQ1l!s9$S1oO2pB1000!s+%S1p!sX'lO2S1qg00VmS1rg00WI!s]%f1O3pB0000i232Ha!x8$3S1sQ1qQ1r!sf'!t$/!sF$t!y,'>g00WmS1ug00XYg00YE!uU%Yn!s-%ZW!s-%[8!uZ%2g00[VS1v!s=%\?g00\^S1wO1O2O3Q!s?$Q1wO2!zq$]=O2!~u$u!{6%0!s0$g00]i!sg%^GS1xQ1Hf2O2f1g00^eS1y!y-$!~6$_CS1z!s5$g00_aS1{g00`ES1|!s;'a0S1}g00aOS1~Q1~g00aoS!}x$bOS21Q!sQ&Q1}Q!sG$Q!sB$c3S22!tR%c^S23!u,$!x7&2S24g00dAS25Q!sA&4O2S26!tb$dhS27O7g00eHS28Q1~O1Q!t79Q!t2$Q26Q25Q24O4Q27O7O8g00ej!sW+20O2S29g00fLf0f2Q1^g00g>S2:g00g^S2;!zM%!s6$h>f0f2O2Q2;O3dg00hj!tp$Wf1O3O4S2<i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!yT$7i284__x!~t%8!y?'SQ1H!#47$S2=!s5+2O3!yo-7!s+$8f0Q1Zf3f6O3i297__arith!t9$9i2:7__sat13!s7$:i2;!s7&4!s7$;i2<3z12!s3$<i2=3H!s3&=i2>4cstr!s4$>i2?4LEN0!s4$?O4Q1TQ17f6!z`$iI!#9206f5O6O6!zQ$k8S2>!#8{&Q1wO3Q1QQ11Q1<O1S2?g00l[S2@p,2a1g00nBS2A!#=`'g00njS2B!~P'2CO1S2DO1S2Eg00oOS2FQ2EQ1kQ!sK-Gg0102S2HQ2EQ2GO2O3S2IO2S2JO2Q2?!xJ$?f0g010eS2KQ1<g011KS2LQ1D!sX$S2MO2S2NO3i2@1b!wd$@Q1^Q2?Q2N!y5&?Q2NQ2NO3eg011iS2Og012QS2P!uD&13=S2Q!to$<Q2IO3S2RO3S2Sg013hS2T!sN$!tt$IO3O6!s|'S!t#$?eO3g015QS2UQ18g017:p,2rap,2spp,2gpp,2tpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1p,1Fp,2fcp,2a0!t_$p,2a2!wz%p,1mOGS2Vg018f!tL:t0p,2t1p,2t2!t[0!sv12a3p,2a4p,2a5p,2a6p,2a7!u'Y2t3p,2t4p,2t5p,2t6OOp,1FQ!x=$Q!#8v%3!y,$!s+'!s//!s2%!s%+15O1!s$,S2W!s,%XO1S2Y!s2%Z!sH-2S2[!vS$Q28Q2?O1S2\!#Ea$1:DS2]Q18O1Q2F!{/$:O1S2^!zb&!tX5!tp+!s//!tg,!s8%!{^$_!tW%`O1S2a!t~/!s>%b!s95cQ2HQ2^Q2c!{k%dg01;lS2eQ2P!tm&!tV&!|I&fO1S2g!tz$_O1S2h!sg$!s7%b!#9k%2F!s8'BQ2f!s^%i!sN-a!sN'IO4S2j!wR$5O1S2kg01<XS2lg01>6S2m!{S$!s+?g01>c!w#&ng01?PS2oQ2?!x_%2Q2nO4S2pQ!s;'a5!s;&!s8+t2O2S2q!s{'n!s?+s7!sf+r!sV-gpO2S2s!tY1!s\-3!t/3a1O2!sN43s11!sO&O4S2tO4S2u!sY+raO2S2v!uk7!t8,a7!t83s!t872s9!t7-w!un,0O2S2x!u><!vG'S2y!s;%!#5,$!sO4t4!sO+zO4O4O4Q2\!w{=!u6-6!u640!u688!u6+!tC,p!sP,!sV44!wH42!u/8!wp'!v8%{!sg,!xP$|!u4As2!t44!vo$}!sQ43s10!wH-~!tO,1O2S30!t0<!z~+31!t3,4!uA8!ws+32!uF&33O4!#5E6!#35%ZO1S34!~f+35O2S36!#4`%\p,1mQ!#4S%O7Q1^g01@2S37Q11Q2^O1S38O1S39Q2oQ38Q2dO2S3:!#;<$39g01@TS3;Q18Q2[O2Q3:O3dQ1^Q2:g01AVS3<O2S3=!#Az&1B6S3>Q2dO1Q3<!sR&37Q1Gg01C6S3?!#RX$3@O1S3A!tD$@Q1JQ!s?$Q2jQ2kO4O2S3B!tR&Ag01CbS3C!s{&BO3dg01DSS3D!v[$?g01F9S3Eg01GAS3FQ2l!wP1uQ!}8,wQ!|8,!{u&f0O2S3GQ!{\%S3H!{_%33O4S3I!wA$!vo;O2i2A1tpB012A!#=c$f0O5Q1QQ1Hg01HHS3JQ1DQ2kO2S3K!s<&hS3L!vq$V!tzS!xs%!u$%MO2S3NQ!}c/!yB+!u#<3i2B1z!u#$BQ2U!tT'!tQTQ3KO2S3OO2!vV+PO4S3Q!vY,R!tX>Q2FQ!#;o4!#;c-!s8/!s22!sJ3;!{`%S!{i'T!s,%U!#;k2!s$3S3V!#;{%3VO2O3S3Wg01JES3Xg01K1S3Y!#;H%!#;c-!s~$!#;c,W!sA-S!sA,12!#<F$3Z!}i0!u;&6!tV1[Q2HQ3ZQ3[!tV%\O4S3]Q2kQ2lQ!vg&2:!{R%KcS3^!wH$O!~q'WO2S3_O3S3`!#3+8!vY2!#A&$!tI%a!s,%!#?8'S3cO2S3d!#B<5!#3m-eO2S3fn010!s#$20000S3g!#3~;Q!#3i'3!t|$h!#3i&Q!#3d$36O2Q3hO3dQ!#3T&Q3>Q3W!#3O/!#373!vC$!#37$i!#37&Q3C!s^&i!#32$LPS3jQ2?Q3EQ!~}%!vq%f0!~4;!#[H$S3k!w<%Q!w7'g01N6S3lO3g01N[S3m!s>$6Q2QQ3Z!s2$\O3O3Q!s?,!vd$!~]%nO3!vO-101Q3gg01O@S3oQ3`Q35Q3cQ3eQ2k!x{$\!#[W%3cO2!s1'eO2O9O4Q3`Q2:!#7/$!~l%p!vS'`f0O3S3q!s3$qQ!#3p-!y`/f1Q3dQ!x13!#3<<C4KsalpB112Cf1!t;+Q2;O3!#]O&!#Zz,W!#dT$Q3_O2S3rO3S3sdS3tQ3s!#5t$Q3r!#R^%2:g01PjS3u!sZ'OO2S3v!uN%w!t0$!#4_$f1!#_?$6!tM'uQ3v!{e&x!sN$g01QGS3y!t/$v!t/+Q3uf0!sO&z!sw/0Q3Kg01QcS3{!s1%SRS3|!#7Y$Q1bQ1aQ1cQ1eQ1fQ!#];+1U9S3}!#8#+~!#[W&DO2S40!s4&!sB$41!s4&3KO2S4!#\x043Q1nQ1pQ1sQ1t!#Zn&!#Zl&Q!#ZN%Q!#ZG'1UjS44!#X^8!#Xu=g01VNS45!wk'S46g01W1S47Q!s<%!ty%8!#Y=%!#Yj@48g01WXS49g01X!}=$!t%&lO2Q1<O3!#Z+&7Q29Q2<!#X|$!#Xp$!#Xg$Q1g!#`N%!tG%:Q1d!w7$oO2O2f!#Vz$9!#Wo$!#Wd&D!#Wu%!si%DS4;!#Wq$!#Wj$!#Wb$!#WZ%3O2S4<!y=0K!uo&=!zo&!#Ys$g!y5,1!z,$4>!sF&SQ1Hf2f1O3S4?!wt'@Q2!#4J'u!sD$2S4A!sX$S4B!sL%Q4B!sd&3f2O3S4C!s>%g01Xb!t4%f1n20!},'1!}-$000i2E1m!zU$E!#jH$S4D!tv&4@!}-$E!s+$0S4E!zv$!#]/%S4F!}'&!u[%3S4GQ1Q!#8{$YBS4Hp,2a0Q2AQ2EQ!#Y;%!#:S$E!v3$O3S4IO2O!#X~-!#G+$!|4%@S4J!}j&1=!|a'?Q3M!sK/B!tA%!t9%4J!#Y6$!#Gr%!sW%p!#U{&0O3e!#9T&=O2S4Kg01Zi!sA%1O6Q!#od%!wv$Lg01\SS4MQ1=O1S4NO6Q2Og01]4S4O!uP&!#Yn&4IO3O3S4Pg01]`S4Q!sF&E!s@%6S4R!u3&4P!sA&?eO3S4S!#AA+!#@E&d!#@EL!#U6:!#>3/fO1S4TO!#?i24!#@43S4!#?|&4!#?|$4WQ2eQ4O!#?r54!#?r1kQ4TO1S4X!sI&4X!sD$4IO4S4Y!#?6%!#CsJ}!#C`&4Z!#G8,4[!#Yr9!#?%+O2S4\!#>HE4!xP$]O2S4^Q!#>K/dO2Q4]!#>K24!#>K'S4_!#>N8!u[$O4O2S4`!#>N-!sa$4`!sa$aQ!#JX&!#>O,!#I^$!u,;!#>P%A!yN'!#I[&2?Q!#cV$0Q!#bO1!#>7&LQ1=!#bE$4bO2S4c!|c'!#b@%4c!#b@'4cQ4c!|&$OQ2!z^'RO3S4dQ!#av$0!#av34dQ4c!{+%!{%,!wi&!uC9!{%E!#]#2!s2+`O1S4e!zn5f!s95g!{%'g!{%%hQ!#\w'!#\?+!t#%!#\}$4iO1S4jO1S4k!{F-f!{F0!{>+1kQ!tW$!#\j'4l!{C7!s+5!#\-%!w=%!#UK$qQ!#[\$sQ2tO4Q2vQ!{V/!#T$9!{Y&!#Gc$4m!uo,nO2S4o!{cGhO2S4p!#G,14\O2Q4p!{`4h!#G,@!uu$!{]%q!{]0hO1Q4q!su$!{Z4!vID3G!vA8S4r!vD8!um;!|K,dQ4c!#R~+Q3J!|'$kO2S4s!s7$!#Rt:!tl8N!x/M!ti<3!#Rh?!yV=!y$%4sO2S4t!yaJS4u!t[>!#RpA!#O'4!}f8!#9l2!s;'4j!z]%v!}]1w!s3/xO1!s$AS4y!~5'y!~5%zQ3Xg01_I!}W'!}r/x!#S-;4w!sA,!#R~-!uU8!u1%!tZ5{!#S:%4{!tZ%|O4S4}!~e&!w1&!#S:&`;S4~!#O+%4tQ3_O3O1S50!#mY8!vu,XO1S5!tH352O2S53!sb6!~g-54O2S55!#S#156!~xGzO2S57!~x3oO2Q57!~x4z!~xB}!~x'58!~x0zO1Q58!su$!#Rz0!vY%!#RzB!#Rw%!vt0lO3O1!#RY%4o!#Rr+4|!#Rr,4oQ!#Rg556Q3oQ50Q4nQ52Q54!#Rb%4|!#Pj%52!#Rb'54!#Rb%50!u{$!#RX&50f0O3S59!s3$9!#3T/!x~/f1Q53Q!wb3!#RX<F4Kd!#RX%F!#RX'50!#JG$!#R09!v7$!#R-&4tO2S5:f0O2O1S5;!#R0=!s]%5:!#Hg$1S5<!t5&y!up$:!t/1zO1S5=!#R-04sQ3{!s+$|!#6\$!#Q|:Q3}!#6}'5>!#Qw&=O2S5?Q!#Ql'4s!$/c15@Q4;i2G!#NL%6pB212G!#NI?5A!uV24s!#IT$5BO1S5C!#MW$5Dg01`YS5EQ5D!w+'B!{B$S5F!#Ms%5FQ5D!#Mg'a4Q5BO1f0O4Q5FQ!#O;14>!sc$g01aUS5GQ4?O1!u;'HQ5GQ2=O!x='4A!t7&I!t7'IQ5GQ4C!sY'g01an!#N}>!{}%!s+$2S5!$=#&5H!yN$1!s+$2S5K!wh%!#Nx%5LQ5GQ!#N{$!v2%3S5MO1g01bOp,1mfKQ1Wp!#|G/0!#|t4a4Q4tp!#|T-t3g01d=S5NQ1E!v0$!$=/-KO4S5OQ1gQ!$'6'KQ1@Q1WO!td$P!sX$F!s+$NQ1OO2S5QO2S5RO2S5SO2fIQ5NQ5OQ5SfE!s1$PQ5RfDQ5NQ1FQ5QfH!s1$NQ1O!#7#$dXQ1M!{u%!{m$!~&$37Q17O1!u_$1O1O2!$60$!vb'TfF!#iP$O4O4S5U!{/=~Q!#Y?0p-0!s%/!wR$!#YQ2xQ1Hf1O2S5V!#YV&Q1{!#XE7!#Yh8g01f:S5W!sB7f3O6!s]:Q!sX:4!sXT5!sXT6!sX=!#[8@6Q49Q26O!#Zv$S5X!t0;7O6O7!s$'S5YQ!$7+&!tE]4!tE,ZQ5XO7O8!#\E:!yP$7i2H4__p!}B%Hi2I4__p!#:U$Ii2J4__p!#6,$Ji2K4__p4!s4$Ki2L4__p5!s4$L!yZ7gf1Q1gf2Q1gf3Q1gf4!$@#&W!~w$5O2!s$'!s?+!#5@%[!sM&!z0$\!$>5/!$7D$!#3/$I!s+$J!s+$K!s+$Lf0Q1!$D&$oO2S5]!so$L!s4&^Q5?!s7$KQ1DQ1AO2!s?&_Q40Q1Ap,2ABO7!#_64S5`!#_-%5a!#7c:!#[;&D!#9l&?p,2a1Q3M!#9f&g01f^S5b!#G9+1DO2p!$5%%g:S5c!s3$O1O4!tr'!v,$dQ4MQ1DO1O6S5e!t7'A!t702!t7-Q!t20A!t2%2Q!t,%2!$?y$1hiS5f!$DS&S5gg01iFQ1A!t4%h!#]Z4!#SZ$!t444K!s?%!t+%0!u3$4LQ4NO6S5iOC!v<$Fi2M1H!s1$M!s7%!s+4M!s|$F!#>p+3<!#>p=5;!sF$!#>V85<!sc&!#>F35=!s]/0Q4sQ!#<^,5C!#:v%jQ5EQ5j!#<F+!#<b$k!#;5&kQ5j!#;0'ig!#<F,kQ4DQ4EQ5LQ5Mg01jI!#:8`Q!#7p=5>Q5@Q!zP&!#?;;Q5eQ5hQ!wQ,!wLGn0112@01!#EG$f0O1!sJ-@OBQ4bg01l7S5lQ1=O1O6OBi2N3sfE!sI$NOB!s-%!s+$C!tA-C!s81012C!w,&3`!xaA3w!xa>3x!xa/!#o3/z!xa13KQ!#id,4!y#%Q5JQ5KQ4FQ5GQ4GO1!#ci4f!#}0[!#Q%:!s;&;!#Lu+m!#MS0!s$5S5n!#Pc%5nO2O3S5oQ3XQ!#|i'1kQ2DO1!#PK+!sy$!#Pf81:!sA%S5p!#Pi+4vO1S5q!#P<%5q!sG%rO4S5s!#|P5!#L>$!#4-%_O3S5t!$0H9!ut$!#P+&S5u!uH,vO2S5w!#[}8!sc&!$>h$5xO1S5y!s`,zO2S5{!#PD2|!#PDE5oO2S5}!#|E2fO2Q5}!#PD25o!#PD@!v8$!#PD$~!#PD-!s^$5~!#PD%!#{e0!vQ&l!#{D+f!#Oi+5r!#{]-f!#Oi7|Q3oQ5tQ3eQ5vQ5z!#Oi%5r!#O^&v!#Oi+z!#Oi&tQ!#Oi/tf0O3S60Q2:Q60!#{C>5wQ!w/3!#Oi<O2K!#=B$O!#Og+t!#Og@3uQ1Af0O2S61!#za@!#:O&6!$PG$!#6m$f0!s>%f1O3S6!$ZV'!sQ$3S64Q4RQ!#nu55w!~284WQ!#lm'!#l/;!{$,O2S65!z2:!#kq15w!#kq'4_Q!#jz>!sx;!#jz6g01mZp,1mfH!#9]Hp!$JG3t3Q!#Ll8HO4S66!#Ll/H!#Ll,67Q5RO2S68O2fFQ5NQ66Q68fB!s1$7Q5RfA!#LV+E!#LV+5TfC!#Kv+!#;%<!#BV$!#:u@!#9b/O!#9b,O!#9\,O!zH,!#9\?61!#9\=62!#8|-63Q5GQ64O1!#oD%!#y3$1!#y30kQ14!#78%!s4+O2O3S69O2S6:!#oo6!#D'%!sS'S6;O2S6<!#ot16<!#ot'6<Q6<!#ot%!#x7$1!#x7+69O3S6=O3S6>Q!#x5$1Q2E!s>$!#p&'6>Q6<!#p&2!|6'{!#p&U!#;?:!s8%!#x'$S6?O!#;$26@!s95A!#;;%6A!vX%B!#x2/!}M%4iO1!#;@-!sn$!#;@+!$M`-!tD$2O3Q69O4S6C!#ot/!$<C$!#i8%{Q!$FO+~Q!$EK'!$E0&!wI%!$Dk'6DO4S6E!#38:!#:X'O2S6F!#:DE6BO2S6G!#:D15{O2Q6G!#:D26B!#:D@!u]$O4O2S6H!#:D-!s^$6H!#o\>!v1J3G!v%+!#m`%!u\;!#4t'!z4$!#xn,4HQ3lQ!{{:!{u,I!$&K'6J!#yP&!|G+W!sf$O2Q6!$&7%Q6I!|7,IQ6I!$&1,KQ3r!sV&g01oH!se+6!|Y%!t]$!|I$KQ4QQ3l!|G5KQ6I!|G3!xs&!uv9!#yKG!$B6%6L!{t5M!{t'M!{t%N!{t0!#ml-!sd$2O3Q5p!{R&O!#xHP!vX$!#u,76PQ2vQ3P!#qh$!{`%Qp,!$MP:5xO1S6R!{h/S!{hGNO2S6T!{h26FO2Q6T!{h4N!{hBO!{h+U!{h0NO1Q6U!#xFD!#wq$!uj/!xT%S!{LCKQ6I!{L$!#?n1!vP&!sg9!#?n/!tU/!wA%!#v'&!tU+!#3x4!w61V!#@2H6S!#@2C!t[5!$O,&!v2,V!#@NN216Q1Bp,1mfJ!#@Q4Q6<!#@T5!#f=/22dS6WQ1!$xz$@Q1@Q5gQ1A!#G$%1R!#Th%1@O2!#?S;!$>[/!#d34!#d%,!$>=@23AQ!$p<$46O3Q25!#aC+!#_r@!#?l%1HQ5f!$Ax%f0O3!#^6$f0Q1A!#T6%!#]3/!#AX:O8!#CZ9JO4S6X!#CZ/J!#CZ-Y!#CZ%ZO2!#hi$6XQ6Z!#i#$!sC$fC!#CZ+G!#CZ/E!#CZE!#hO3g023d!$Ce&!#lR+2kQ1WO3O1!s6&1DQ1Kg024EQ2kg024b!sZ'O2Q3KO!$q|'g025?!$E'&^g025fg026LO2Q4:eO3Q1gQ42Q1hQ3K!sf&g027!s'$N!$E='6[eQ6[!#j;E!#j1Cg0296!#fOT!$vl$!#fO'O6!#gE'!#k@9!#ggD5Z!#gjD7!zl,O7O8!#gfB!s+$H!s+$I!s+$J!s+$K!s+$!#g>7SQ1H!{D%3g029Z!}Q'!#gQ2f5Q1gQ5\f6!#gO05[!$FL$f!s8$!#vm-!#gGI5]Q!#g1$!#fv&f>!#fx$8!|k%!t3'iO2ei2P2H!}'%Pi2Q2H!$GT$Q!s+$M!}=4D!}C;!#Ku'Q!#4U$!#@@&O1S6\Q6\Q6;Q1KQ5d!#@u+!#4j%2!$G7%Q6\!#4j~!#4j&:7S6]!#4m&!$K/$!#BV+^!#4}$!sG%!sM,6O3Q6^!$KP'!#5;J1Kf0!ue/K!s8&WO2!#M?-!#5U+D!#5UPOE!#P$&!s-3!s+$!#P8;!#d'9!sJ%@!sj&!#cZA!sj:C!sj'Q2MQ5l!#lC%!te'i2R2CP!s2$Ri2S3DST!s3$Si2T2W!t:%Ti2U2MU!s2$Ui2V2M!},%Vi2W3SRC!s3$Wi2X4DST!#xl$Xi2Y4junk!s4$Yo").
Qed.
End Proofs.

Lemma memcpy_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (src junk : list byte),
  bytes_at psegs m (bv_unsigned a1) src ->
  length src = Z.to_nat (bv_unsigned a2) ->
  rw_cells psegs m (bv_unsigned a0) [CB (Z.to_nat (bv_unsigned a2)) junk] ->
  (bv_unsigned a1 + bv_unsigned a2 <= bv_unsigned a0 \/ bv_unsigned a0 + bv_unsigned a2 <= bv_unsigned a1)%Z ->
  mem_inv psegs m ->
  evt psegs (memcpy_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 src m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x27894) fc None m (seg_rom psegs)).
Proof.
  intros until junk. intros SRC LEN DST SEP MI.
  eapply memcpy_body; try eassumption.
  pose proof (rw_cells_bound _ _ _ _ DST) as B. cbn [cells_size csize Nat.add] in B.
  pose proof (bytes_at_bound _ _ _ _ SRC) as B2.
  pose proof (bv_unsigned_in_range 64 a2) as R. unfold bv_modulus in R. cbn in R. cbn. lia.
Qed.
