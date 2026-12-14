(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import StrFun.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_memcpy () := KReplay.lz_vm "#$3SI47Corelib4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K!si+7Numbers7BinNums1N02!sD=8positive!sKI3C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only3Lib4Step8rw_cells!t0w5Image5psegsC!vk@;bv_unsignedK!w]A2I!txwCells4cell00K!t/~ell05C56Stdlib6ZArith6BinInt1Z6to_nat!uxB1!wrw3Mem8bytes_at!t/{7mem_inv!z'xFrame:munch_refl!~==prod00I!}r=Z!~8/!sd81!x2<3add!uV}5!uV$!v^~wmono!v^$!u;~!t3$!y{xArrAu8arr_of_!#52~3Arr5!t8$!t+s4Spec6StrFun8copied_0C!zM15Logic8eq_ind_r!{Q<3nat!{P/!sc-2eq0!s}3!s_,6lengthC4!{L&9micromega;ZifyClasses;rew_iff_rev!{w=max!#;n=Z!|Z>6of_nat!tTB5mkrel!v@87iff_sym!t034Znat5Nat2Z7inj_iff!t3Eapp!sK68ZifyInst@!t{%_!#7j$_eqK!w=;1!t:B7!vu&!u+>9is_nonneg!v[<2le!sB<8max_spec!y19or!yK:3and00!tA>t!sB<>pow_po!u,'!y$@2!yc=pow!th84True!ti>:pow!tI&I!wD5:ZM!wO,!s_$!~#$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!vd@3!t6K2K!#3F?!sEB1!vBN!sR76VarMap1t!u#8!sD,2!sD@1I!sD?!x675Tauto8GFormula08I!vMC7!sQ'0C!su;5eKind!#?a<uni!t\?4kind!vD8!t|34K!t|L1!y]>5PExpr!zzF3Op2!z-/!uO8!sF=6option02!vX<8B!t~&C!ye@CZ!sT$Checker_sou!w5?bool!#CR>!sF$1!t@A=!t@0C!y}<4find!#>K~B!#@^&_CB_!#=6%!t=~6!#?b$!t1s6Common8PropExec6v_andi!#P-@9bv_!#P+2!#S5<1K!#ThC1!t>ADZ_to_bv_obligation_!sYB7!sY&!#9x;4landC4ELinuxProcessSemantics5Riscv3Sem5alu64K!sN@5Instr5aluop0:!szA7Prelude4sext!x;~!x;$8alu!x=%!#HAu8StepFast;sf_evt_step!t7s1P8F_memcpy;!s,%_post!#L{|3mkR!w]~!w]$7seg_rom!ylHinstr08!uhw6MState2MSK!zrItree02!sSO!#9yD1I!sHC0!|`;?!s<2>!tO$!sE+:fetch_word!#9iA2!t0Z8is_ecallI!x8M0!~~BDecodeC:d!s-$_any!}s~st8sf_congTK!uyY>machine_result01I!snY=!sn'stat!#JX>6modul!#WUw4Exec3evt!}ON5!sRG;branch_cond01!#8oH6bv_eqb!xk~!xk,1!#;ND2w0!#<_@6bv_!#_Ry!t~+<sf_!vi&pc!#QK<eqb!#V}76!#Z?$!tqw7ZBridgeBinr64!#j['_lit!t=~e:zr_mod_any!#G059SatDivModCZ!sM$!#Sw$!#UI'!#LDC5!#KqD1!#KqH5!sMI3!t?E7!~x=eqb_eq!#GH~!#GH&d!#B1x4Step@!#Fk&lit_self!ug<7add_0_r!#EtM1!#EI~!#EI+ddi!#5nS2!#d+;4neg!~095proj!#P?+4Bool!s'$=negb_true!#b'$!sb63no!#^]<7eqb_neqC:!#FN{!su&6mc_71c!#b|73and!#sfx!#Fk$7outside!~iF3!#6P;sym!#Es}C!{t'!#z1,!#8H<sub!xA=sub_0_r!yD6>!yD$fals!yE%!xc~!xc-ec!vVs!#V-/land_3!{#~!{#04!#5f{D!#<;'!xy'add!uM~!uM-6e4C3!#A'$7tactics<f_equal_help!#:LD4!zM=div_mo!{3>mul!sC=di!#X%<=mod_pos_b!#_u?:comparison!#_{=!sL/2!#4T7!#lZ$!#4Uw9LiaTuning9zify_don!#4[F7!#nR75False!#fm7!w|23".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.  (* [comment removed for export] *)
Open Scope bv_scope.

Definition memcpy_entry := 0x2784c%Z.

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
    evt psegs POST (ST 0x27c0c m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evt psegs POST (ST 0x27be0 m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evt psegs POST (ST 0x27bd8 m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evt psegs POST (ST 0x27b8c m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evt psegs POST (ST 0x278b4 m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evt psegs POST (ST 0x27b84 m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evt psegs POST (ST 0x278ac m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evt psegs POST (ST 0x27af8 m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evt psegs POST (ST 0x279c8 m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evt psegs POST (ST 0x279a8 m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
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
    evt psegs POST (ST 0x27978 m1 x5 x6 x7 xa1 xa2 xa3 (Z_to_bv 64 15) x15 x16 x17 x28).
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
    evt psegs POST (ST 0x2796c m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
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
    evt psegs POST (ST 0x278f0 m1 x5 x6 x7 xa1 xa2 xa3 (LW w) (Z_to_bv 64 17) x16 x17 x28).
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
    evt psegs POST (ST 0x278d4 m1 x5 x6 x7 xa1 xa2 xa3 (LW w) x15 x16 x17 x28).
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
    evt psegs POST (ST 0x279f8 m1 x5 x6 x7 xa1 xa2 xa3 (LW w) (Z_to_bv 64 18) x16 x17 x28).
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
    evt psegs POST (ST 0x279e4 m1 x5 x6 x7 xa1 xa2 xa3 (LW w) x15 x16 x17 x28).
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
    evt psegs POST (ST 0x27a8c m1 x5 x6 x7 xa1 xa2 xa3 (LW w) (Z_to_bv 64 16) x16 x17 x28).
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
    evt psegs POST (ST 0x27a68 m1 x5 x6 x7 xa1 xa2 xa3 (LW w) x15 x16 x17 x28).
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
    evt psegs POST (ST 0x278c0 m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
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
    evt psegs POST (ST 0x2789c m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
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
    evt psegs POST (ST 0x27894 m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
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
    evt psegs POST (ST 0x27864 m1 x5 x6 x7 xa1 xa2 xa3 xa4 (Z_to_bv 64 1) x16 x17 x28).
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
    evt psegs POST (ST 0x2784c m t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3).
  Proof using AB LEN SEP.
    ltac2:(KReplay.run1z (kr_t_F_memcpy ()) [] "#%>;p%1p%2p%3p%4p%5p%6p'2g0000S10g000PS11g0013S12g001QS13Q!s%$g0026S14O1O1S15O1S16!s2%7O1g002[g004=S18p,1mg005]S19Q12Q!sh'Q!sW':O1S1;O1S1<p,2a0O2S1=g006GS1>g006gS1?g008Hg009iS1@Q19Q!sS%2O2S1AO1S1Bf0O2g00:IS1CQ1?O1O3O4g00:iQ!tS%!s\,1O2S1Dp,3srcO4S1Eg00<J!sM&O2S1Fg00=jQ!tM$?OS1Gg00?oS1HQ1HO2S1Ig00@MS1JQ!s9$Q!t~$@mS1KQ1=Q1AO2S1LO4Q1CQ1IO1O3S1M!t&%g00AJQ!s4%!s8$3S1Ng00Bj!tM+g00DO!s4&!sI'Og00Eo!u?+=Q1Bf5f4O6g00GYS1P!sA,f5!um$I7!uV%f6g00J\S1Qg00K:S1RQ1BQ1Rg00KYS1SQ1Rf0g00L3S1TQ1!s\&O2S1UO3i201npB012!sI$SQ!sV$!sg$UO3!s4$Hg00M>S1Vg00M[S1W!uu&Xg00N9S1YQ1UO1S1ZO3g00NYS1[!si$H!sr%O1Q1Y!so%O1!s?$Rg00O>!s9%Q1Yf1!sI$f0O1!t@&Rf1f0!st$O[!s1$2O3i211y!tw$1i221x!s1$2S1\!tz$Xg00P>!sv$R!wx'@Q1Hf0!sN%!tQ$HQ1VQ1Wf0O2!sd']g00PcQ1AQ1Ag00QPS1^!sO$AO2O<S1_Q1UQ1ZQ!s<&ZO2S1`O<g00Qj!vI'UQ1B!vI'!sR$XO3S1aQ!u}@\!t#'`!u6$]Q1AO1Q1_O<p,3LENO4S1bQ1ag00RQ!w#&cg00S6S1dQ1W!tZ&eg00SRQ!wZ+fg00T4g00TNS1gg00TiS1h!sF,i!tu'XQ1AO3O2Q1gQ1d!uw$WO2!sD-WO3O!}2$j!s5$Hg00UEg00UmS1k!~;$!~x&lQ1kQ!~<%!|h$nQ!t?&lO2Q!tz&mO2!s<%g00VKQ1l!s9$S1oO2pB1000!s+%S1p!sX'lO2S1qg00VhS1rg00WD!s]%f1O3pB0000i232Ha!x8$3S1sQ1qQ1r!sf'!t$/!sF$t!y,'>g00WhS1ug00XTg00Y@!uU%Yi!s-%ZR!s-%[!uZ&2g00[QS1v!s=%\:g00\YS1wO1O2O3Q!s?$Q1wO2!zq$]8O2!~u$u!{6%0!s0$g00]d!sg%^BS1xQ1Hf2O2f1g00^`S1y!y-$!~6$_>S1z!s5$g00_\S1{g00`@S1|!s;'`kS1}g00aJS1~Q1~g00ajS!}x$bJS21Q!sQ&Q1}Q!sG$Q!sB%nS22!tR%cYS23!u,$!u['S24g00d<S25Q!sA&4O2S26!tb$dcS27O7g00eCS28Q1~O1Q!t79Q!t2$Q26Q25Q24O4Q27O7O8g00ee!sW+20O2S29g00fGf0f2Q1^g00g9S2:g00gYS2;!zM%!s6$h9f0f2O2Q2;O3dg00he!tp$Wf1O3O4S2<i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!yT$7i284__x!~t%8!y?'SQ1H!#47$S2=!s5+2O3!yo-7!s+$8f0Q1Zf3f6O3i297__arith!t9$9i2:7__sat13!s7$:i2;!s7&4!s7$;i2<3z12!s3$<i2=3H!s3&=i2>4cstr!s4$>i2?4LEN0!s4$?O4Q1TQ17f6!z`$iD!#9206f5O6O6!zQ$k3S2>!#8{&Q1wO3Q1QQ11Q1<O1S2?g00lVS2@p,2a1g00n=S2A!#=`'g00neS2B!~P'2CO1S2DO1S2Eg00oJS2FQ2EQ1kQ!sK-Gg00omS2HQ2EQ2GO2O3S2IO2S2JO2Q2?!xJ$?f0g010`S2KQ1<g011FS2LQ1D!sX$S2MO2S2NO3i2@1b!wd$@Q1^Q2?Q2N!y5&?Q2NQ2NO3eg011dS2Og012LS2P!uD&138S2Q!to$<Q2IO3S2RO3S2Sg013cS2T!sN$!tt$IO3O6!s|'S!t#$?eO3g015LS2UQ18g0175p,2rap,2spp,2gpp,2tpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1p,1Fp,2fcp,2a0!t_$p,2a2!wz%p,1mOGS2Vg018\!tL:t0p,2t1p,2t2!t[0!sv12a3p,2a4p,2a5p,2a6p,2a7!u'Y2t3p,2t4p,2t5p,2t6OOp,1FQ!x=$Q!#8v%3Q2B!y0$!s2'!#DN+!sA'!sG&5O1!s$,S2WO1S2X!s2%YO1S2Z!sF/O2S2[!vS$Q28Q2?O1S2\!#Ea$1::S2]Q18O1Q2F!{/$:O1S2^!zb&!t[5!s/%!sA+!td/!s8,!{^$_!t^%`O1S2a!t^0!s>$b!s95cQ2HQ2^Q2c!{k%dg01;bS2eQ2P!tm&!tV&!|I&fO1S2g!tz$_O1S2h!sg$!s7%b!#9k%2F!s8'BQ2f!s^%i!sN-a!sN'IO4S2j!wR$5O1S2kg01<NS2lg01=lS2m!{S$!s+?g01>Y!w#&ng01?FS2oQ2?!x_%2Q2nO4S2pQ!s;'a5!s;&!s8+t2O2S2q!s{'n!s?+s7!sf+r!sV-gpO2S2s!tY1!s\-3!t/3a1O2!sN43s11!sO&O4S2tO4S2u!sY+raO2S2v!uk7!t8,a7!t83s!t872s9!t7-w!un,0O2S2x!u><!vG'S2y!s;%!#5,$!sO4t4!sO+zO4O4O4Q2\!w{=!u6-6!u640!u688!u6+!tC,p!sP,!sV44!wH42!u/8!wp'!v8%{!sg,!xP$|!u4As2!t44!vo$}!sQ43s10!wH-~!tO,1O2S30!t0<!z~+31!t3,4!uA8!ws+32!uF&33O4!#5E6!#50+ZO1S34O1S3!#51'S36O2S37!#4h%\p,1mQ!#4[%O7Q1^g01?hS38Q11Q2^O1S39O1S3:Q2oQ39Q2dO2S3!#AS%3:g01@JS3<Q18Q2[O2Q3;O3dQ1^Q2:g01ALS3=O2S3>!#B&&1AlS3?Q2dO1Q3=!sR&38Q1Gg01BlS3@!#R`$3AO1S3B!tD$AQ1JQ!s?$Q2jQ2kO4O2S3C!tR&Bg01CXS3D!s{&CO3dg01DIS3E!vc$?g01EoS3Fg01G7S3GQ2l!wX1uQ!}@,wQ!|@,!{}&f0O2S3HQ!{d%S3I!{g%33O4S3J!wI$!vo;O2i2A1tpB012A!#=k$f0O5Q1QQ1Hg01H>S3KQ1DQ2kO2S3L!s<&^S3M!vq$V!tzS!x{%!u$%NO2S3OQ!}k/!yJ+!u#<3i2B1z!u#$BQ2U!tT'!tQTQ3LO2S3PO2!vV+QO4S3R!vY,S!tX>Q2FQ!#;w4!#=c1!#=i4!#<71!s%&;!{`%T!{i'U!s,%V!#;s2!s$3S3W!#<'%3WO2O3S3Xg01J;S3Yg01JgS3Z!#;P%!#;k-!s~$!#;k,W!sA-T!sA,12!#<N$3[!}q6!#]Q$!tV,\Q2HQ3[Q3\!tV%]O4S3^Q2kQ2lQ!vg&2:!{R%KYS3_!wH$P!~y'WO2S3`O3S3a!#348!#?d2W!tK/bO1S3c!s6,!~a$e!#BD5!#3m-fO2S3gn010!s#$20000S3h!#3~;Q!#3i'3XO2S3i!#3i&Q!#3d$37O2Q3iO3dQ!#3T&Q3?Q3X!#3O/!#373!vC$!#37$j!#37&Q3D!s^&j!#32$LFS3kQ2?Q3FQ!~}%!vq%f0!~4;!#[P$S3l!w<%Q!w7'g01MlS3mO3g01NQS3n!s>$7Q2QQ3[!s2$]O3O3Q!s?,!vd$!~]%oO3!vO-101Q3hg01O6S3pQ3aQ36Q3dQ3fQ2k!x{$]!#[_%3dO2!s1'fO2O9O4Q3aQ2:!#7/$!~l%q!vS'af0O3S3r!s3$rQ!#3p-!y`/f1Q3eQ!x13!#3<<C4KsalpB112Cf1!t;+Q2;O3!#]W&!#[&,W!#d\$Q3`O2S3sO3S3tdS3uQ3t!#5t$Q3s!#Rf%2:g01P`S3v!sZ'PO2S3w!uN%x!t0$!#4_$f1!#_G$6!tM'vQ3w!{e&y!sN$g01Q=S3z!t/$w!t/+Q3vf0!sO&{!sw/0Q3Lg01QYS3|!s1%SHS3}!#7Y$Q1bQ1aQ1cQ1eQ1fQ!#]C+1ToS3~!#8#'40!#[_&DO2S41!s4&!sB%!#]=&3LO2S43!#]$/44Q1nQ1pQ1sQ1t!#Zv&!#Zt&Q!#ZV%Q!#ZO'1U`S45!#Xf8!#X}=g01VDS46!wk'S47g01VgS48Q!s<%!ty%9!#YE%!#Yr@49g01WNS4:g01X5!s9$!t%%lO2Q1<O3!#Z4&7Q29Q2<!#Y+$!#Xx$!#Xo$Q1g!#`V%!tG%;Q1d!w7$oO2O2f!#W&$9!#Ww$!#Wl&D!#W}%!si%DS4!s~%!s+%=!#Wj$!#Wb%3O2S4=!y=0L!uo&>!zo&!#Y{$g!y5,1!z,$4?!sF&SQ1Hf2f1O3S4@!wt'AQ!#ZI$!sX%2f1O2S4B!sX$S4C!sL%Q4C!sd&3f2O3S4D!s>%g01XX!t4%f1n20!},'1!}-$000i2E1m!zU$E!#jP$S4E!tv&4A!}-$E!s+$0S4F!zv$!#]7%S4G!}'&!u[%3S4HQ1Q!#8{$Y8S4Ip,2a0Q2AQ2EQ!#YC%!#:S$E!v3$O3S4JO2O!#Y--!#G4$!|4%@S4K!}j&1=!|a'?Q3N!sK/B!tA%!t9%4K!#Y>$!#Gz%!sW%p!#V'&0O!#9T+=O2S4Lg01Z_!sA%1O6Q!#ol%!wv$Mg01\IS4NQ1=O1S4OO6Q2Og01\jS4P!uP&!#Yv&4JO3O3S4Qg01]VS4R!sF&E!s@%6S4S!u3&4Q!sA&?eO3S4T!#AA+!#@E&e!#@EL!#U>:!#<m/fO1S4U!#>5-O1O1S4!#@43S4!#?|&4!wc&XQ2eQ4P!#?r54!#?r1kQ4UO1S4Y!sI&4Y!sD$4JO4S4Z!#?6%!#CsJ}!#C`&4[!#G8,4\!#Yz9!#?%+O2S4]!#>HE4XO2S4^O2S4_Q!#>K/eO2Q4^!#>K24!#>K'S4`!#>N8!u[$O4O2S4a!#>N-!sa$4a!sa$bQ!#JX&!#>O,!#I^$!u,;!#>P%A!yN'!#I[&2?Q!#c^$0Q!#bW1!#>7&LQ1=!#bM$4cO2S4d!|c'!#bH%4d!#bH'4dQ4d!|&$OQ2!{A'RO3S4eQ!#a~$0!#a~34eQ4d!{+%!{%,!wi&!uC9!{%E!#]/2!s2+`O1S4f!zn5g!s95h!{%'h!{%%iQ!#]#'!#\G+!t#%!#],$4jO1S4kO1S4l!{F-g!{F0!{>+1kQ!tW$!#\r'4m!{C7!s+5!#\6%!w=%!#US$qQ!#[d$sQ2tO4Q2vQ!{V/!#T092BQ3bO1S4n!uj,oO2S4p!{^GiO2S4q!#G$14]O2Q4q!{[4i!#G$@!up$!{X%r!{X0iO1Q4r!su$!{U4!vDD3H!v<8S4s!v?8!um;!|F,eQ4d!#Ry+Q3K!{~$kO2S4t!s7$!#Ro:!tl8O!x&M!ti<3!#Rc?!yQ=!x{%4tO2S4u!y\JS4v!t[>!#RkA!}@+!#9R1!}a2!#9g2!s;'4k!z]%w!}X1x!s3/yO1!s$AS4z!~0'z!~0%{Q3Yg01_?!}R'!}m/y!#S%;!tF$!sA&!#Ry-!uU8!u1%!tZ5|!#S5%4|!tZ%}O4S4~!~`&!w1&!#S5&`1S50!#O#%4uQ3`O3O1S51!#m\8!v{0X!t@+52!tM-53O2S54!sg6!~l-55O2S56!#S#157!~}G{O2S58!~}3pO2Q58!~}4{!~}B~!~}'59!~}0{O1Q59!su$!#Rz0!v^%!#RzB!#Rw%!vy0mO3O1!#RY%4p!#Rr+4}!#Rr,4pQ!#Rg557Q3pQ51Q4oQ53Q55!#Rb%4}!#Pj%53!#Rb'55!#Rb%5!tT$!#RX'5!#|<$5:!s3$:!#3Y/!y'/f1Q54Q!wb3!#RX<F4Kd!#RX%F!#RX'51!#JG$!#R09!v7$!#R-&4uO2S5;f0O2O1S5<!#R0=!s]%5;!#Hg$1S5=!t5&z!up$;!t/1{O1S5>!#R-04tQ3|!s+$}!#6a$!#Q|:Q3~!#7&'5?!#Qw&=O2S5@Q!#Ql'4t!$/k15AQ4<i2G!#NL%6pB212G!#NI?5B!uV24t!#IT$5CO1S5D!#MW$5Eg01`OS5FQ5E!sU'C!{B$S5G!#Ms%5GQ5E!#Mg'`jQ5CO1f0O4Q5GQ!#O;14?!sc$g01aKS5HQ4@O1!u;'IQ5HQ2=O!x='4B!t7&J!t7'JQ5HQ4D!sY'g01ad!#N}>!{}%!s+$2S5K!t[&5I!yN$1!s+$2S5L!wh%!#Nx%5MQ5!$+9%!v2&3S5NO1g01bEp,1mfKQ1Wp!#|O/0!#||4a4Q4up!#|\-t3g01cnS5OQ1E!v0$!$=7-KO4S5PQ1gQ!$'>'KQ1@Q1WO!td$Q!sX$F!s+$NQ1OO2S5RO2S5SO2S5TO2fIQ5OQ5PQ5TfE!s1$QQ5SfDQ5OQ1FQ5RfH!s1$NQ1O!#7+$dIQ1M!{u%!{m$!~&$38Q17O1!u_$1O1O2!$68$!vb'UfF!#iP$O4O4S5V!{/<40Q!#Y?0p-0!s%/!wR$!#YQ2xQ1Hf1O2S5W!#YV&Q1{!#XE7!#Yh8g01ekS5X!sB7f3O6!s]:Q!sX:4!sXT5!sXT6!sX=!#[8@7Q4:Q26O!#Zv$S5Y!t0;7O6O7!s$'S5ZQ!$74&!tE]47!tE+[Q5YO7O8!#\E:!yP$7i2H4__p!}B%Hi2I4__p!#:U$Ii2J4__p!#6,$Ji2K4__p4!s4$Ki2L4__p5!s4$L!yZ7gf1Q1gf2Q1gf3Q1gf4!$@/&W!~w$5O2!s$'!s?+!#5@%\!sM&!z0$]!$>=/!$7L$H!s+$!#35$J!s+$K!s+$Lf0Q1hQ1AQ1oO2S5^!so$L!s4&_Q5@!s7$KQ1DQ1AO2!s?&`Q41Q1Ap,2ABO7!#_64S5a!#_-%5b!#7c:!#[;&D!#9l&?p,2a1Q3N!#9f&g01fOS5c!#G>+1DO2p!$51%fkS5d!s3$O1O4!tr'!v,$eQ4NQ1DO1O6S5f!t7'A!t702!t7-Q!t20A!t2%2Q!t,%2!$@%$1hZS5g!$D[&S5hg01i7Q1A!t4%i!#]Z4!#SZ$!t444L!s?%!t+%0!u3$4MQ4OO6S5jOC!v<$Fi2M1H!s1$M!s7%!s+4M!s|$F!#>p+3=!#>p><!sF$!#>V9=!sc&!#>F4>!s]/0Q4tQ!#<^-D!#:v%kQ5FQ5k!#<F+!#<b$l!#;5&lQ5k!#;0'iX!#<F,lQ4EQ4FQ5MQ5Ng01j:!#:8`Q!#7p=5?Q5AQ!zP&!#?;;Q5fQ5iQ!wQ,!wLGn0112@01!#EG$f0O1!sJ-@OBQ4cg01kcS5mQ1=O1O6OBi2N3sfE!sI$NOB!s-%!s+$C!tA-C!s81012C!w,&3a!xaA3x!xa>3y!xa/!#o3/{!xa13LQ!#id,4!y#%Q5KQ5LQ4GQ5HQ4HO1!#ci4g!#}0[!#Q-:!s;&;!#Lu+!#M$'!s$;S5o!#Ph%5oO2O3S5pQ3YQ!#|i'1kQ2DO1!#PP+!sy$!#Pk81:!sA%S5q!#Pn+4wO1S5r!#PA%5r!sG%sO4S5t!#|P5!#L>$!#4-%`O3S5u!#|B852O1S5v!u>,wO2S5x!#[s94O1S5!#Sm'S5zO2S5{!#P,2|!#P,E5pO2S5}!#|-2gO2Q5}!#P,25p!#P,@!uy$!#P,$~!#P,-!s^$5~!#P,%!#{N0!v:&m!#{,+g!#OR+5s!#{F-g!#OR7|Q3pQ5uQ3fQ5wQ5z!#OR%5s!#OG&w!#OR+z!#OR&uQ!#OR/uf0O3S60Q2:Q60!#{+>5xQ!w/3!#OR<O2K!#='$O!#OP+u!#OP@3vQ1Af0O2S61!#zJ@!#:8&6!$P8$!#6V$f0!s>%f1O3S6!$ZG'!sQ$3S64Q4SQ!#n^55x!}s84XQ!#lV'!#kp;!zs,O2S65!z2:!#kZ15x!#kZ'4`Q!#jc>!sx;!#jc6g01mFp,1mfH!#9FHp!$J83t3Q!#LU8HO4S66!#LU/H!#LU,67Q5SO2S68O2fFQ5OQ66Q68fB!s1$7Q5SfA!#L?+E!#L?+5UfC!#K_+!#:j<!#B?$!#:^@!#9K/O!#9K,O!#9E,O!zH,!#9E?61!#9E=62!#8e-63Q5HQ64O1!#o,%!#xt$1!#xt0kQ14!#6y%!s4+O2O3S69O2S6:!#oX6!#Cl%!sS'S6;O2S6<!#o]16<!#o]'6<Q6<!#o]%!#wx$1!#wx+69O3S6=O3S6>Q!#wv$1Q2E!s>$!#ok'6>Q6<!#ok2!|6'{!#okU!#;$:!s8%!#wl$S6?O!#:i26@!s95A!#:|%6A!vX%B!#ws/!}M%4jO1!#;%-!sn$!#;%+!$MQ-!tD$2O3Q69O4S6C!#o]/!$<+$!#h~%{Q!$F@+~Q!$E<'!$Dy&!wI%!$D\'6DO4S6E!#38:!#gG+2S6F!#:DE6BO2S6G!#:D15{O2Q6G!#:D26B!#:D@!u]$O4O2S6H!#:D-!s^$6H!#oJ>!v1J3H!v%+!#mN%!u\;!#4t'!z4$!#xW,4IQ3mQ!{{:!{u,I!$&4'6J!#y9&!|G+W!sf$O2Q6J!|7'I!|7,IQ6I!$%r,KQ3s!sV&g01no!se+6!|Y%!t]$!|I$KQ4RQ3m!|G5KQ6I!|G3!xs&!uv9!#y4G!$Aw%6L!{t5M!{t'M!{t%N!{t0!#mZ-!sd$2O3Q5q!{R&O!#x1P!vX$!#ts76PQ2vQ3Q!#qV$!{`%Qp,!$MA:!uN&Y!u:'R!{r/S!{rGNO2S6T!{r26FO2Q6T!{r4N!{rBO!{r+U!{r0NO1Q6U!#x>D!#wi$!ut/!x^%S!{VCKQ6I!{V$!#?x1!vZ&!sg9!#?x/!tU/!wK%!#u{&!tU+!#4&4!w61V!#@<H6S!#@<C!t[5!$Nx&!v2,V!#@XN20]Q1Bp,1mfJ!#@[4Q6<!#@^5!#f0/22FS6WQ1!$xu$@Q1@Q5!#[@$!$AU$R!#T[%1@O2!#?];!$>N/!#c~4!#ct,!$>0@22cQ!$p7$47O3Q25!#a6+!#_e@!#?v%1HQ5g!$Ak%f0O3!#^%$f0Q1A!#T%%!#\~/!#Ab:O8!#Cd9JO4S6X!#Cd/J!#Cd-Y!#Cd%ZO2!#h\$6XQ6Z!#hr$!sC$fC!#Cd+G!#Cd/E!#CdE!#hB3g023F!$CX&!#lE+2kQ1WO3O1!s6&1DQ1Kg023gQ2kg024D!sZ'O2Q3LO!$qw'g024a!$Dv&^g025Hg025nO2Q4;eO3Q1gQ43Q1hQ3L!sf&g026Tg0270!$E0'6[eQ6[!#j-E!#i|Cg028X!#fBT!$vg$!#fB'O6!#g8'!#k39!#gZD5[!#g]D8!zl,O7O8!#gYB!s+$H!s+$I!s+$J!s+$K!s+$!#g17SQ1H!{D%3g029<!}Q'!#gD2f5Q1gQ5]f6!#gB05\!$F?$f!s8$!#v`-!#g:I5^Q!#f|$!#fi&f>!#fk$8!|k%!t3'iO2ei2P2H!}'%Pi2Q2H!$GG$Q!s+$M!}=4D!}C;!#L#'Q!#4U$!#@J&O1S6\Q6\Q6;Q1KQ5e!#A#+!#4j%2?!v?&6\!#4j~!#4j&9YS6]!#4m&!$Jz$!#B`+^!#4}$!sG%!sM,7O3Q6^!$KC'!#5;J1Kf0!ue/K!s8&WO2!#MI-!#5U+D!#5UPOE!#P2&!s-3!s+$!#PB;!#cv9!sJ%@!sj&!#cMA!sj:C!sj'Q2MQ5m!#l6%!te'i2R2CP!s2$Ri2S3DST!s3$Si2T2W!t:%Ti2U2MU!s2$Ui2V2M!},%Vi2W3SRC!s3$Wi2X4DST!#x_$Xi2Y4junk!s4$Yo").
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
        F (Z_to_bv 64 0x2784c) fc None m (seg_rom psegs)).
Proof.
  intros until junk. intros SRC LEN DST SEP MI.
  eapply memcpy_body; try eassumption.
  pose proof (rw_cells_bound _ _ _ _ DST) as B. cbn [cells_size csize Nat.add] in B.
  pose proof (bytes_at_bound _ _ _ _ SRC) as B2.
  pose proof (bv_unsigned_in_range 64 a2) as R. unfold bv_modulus in R. cbn in R. cbn. lia.
Qed.
