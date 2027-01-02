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
Ltac2 kr_t_F_memcpy () := KReplay.lz_vm "#$3SI47Corelib4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K!si+7Numbers7BinNums1N02!sD=8positive!sKI3C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only3Lib4Step8rw_cells!t0w5Image5usegsC!vk@;bv_unsignedK!w]A2I!txwCells4cell00K!t/~ell05C56Stdlib6ZArith6BinInt1Z6to_nat!uxB1!wrw3Mem8bytes_at!t/{7mem_inv!z'xFrame:munch_refl!~==prod00I!}r=Z!~8/!sd81!x2<3add!uV}5!uV$!v^~wmono!v^$!u;~!t3$!y{xArrAu8arr_of_!#52~3Arr5!t8$!t+s4Spec6StrFun8copied_0C!zM15Logic8eq_ind_r!{Q<3nat!{P/!sc-2eq0!s}3!s_,6lengthC4!{L&9micromega;ZifyClasses;rew_iff_rev!{w=max!#;n=Z!|Z>6of_nat!tTB5mkrel!v@87iff_sym!t034Znat5Nat2Z7inj_iff!t3Eapp!sK68ZifyInst@!t{%_!#7j$_eqK!w=;1!t:B7!vu&!u+>9is_nonneg!v[<2le!sB<8max_spec!y19or!yK:3and00!tA>t!sB<>pow_po!u,'!y$@2!yc=pow!th84True!ti>:pow!tI&I!wD5:ZM!wO,!s_$!~#$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!vd@3!t6K2K!#3F?!sEB1!vBN!sR76VarMap1t!u#8!sD,2!sD@1I!sD?!x675Tauto8GFormula08I!vMC7!sQ'0C!su;5eKind!#?a<uni!t\?4kind!vD8!t|34K!t|L1!y]>5PExpr!zzF3Op2!z-/!uO8!sF=6option02!vX<8B!t~&C!ye@CZ!sT$Checker_sou!w5?bool!#CR>!sF$1!t@A=!t@0C!y}<4find!#>K~B!#@^&_CB_!#=6%!t=~6!#?b$!t1s6Common8PropExec6v_andi!#P-@9bv_!#P+2!#S5<1K!#ThC1!t>ADZ_to_bv_obligation_!sYB7!sY&!#9x;4landC4ELinuxProcessSemantics5Riscv3Sem5alu64K!sN@5Instr5aluop0:!szA7Prelude4sext!x;~!x;$8alu!x=%!#HAu8StepFast;sf_evt_step!t7s1U8F_memcpy;!s,%_post!#L{|3mkR!w]~!w]$7seg_rom!ylHinstr08!uhw6MState2MSK!zrItree02!sSO!#9yD1I!sHC0!|`;?!s<2>!tO$!sE+:fetch_word!#9iA2!t0Z8is_ecallI!x8M0!~~BDecodeC:d!s-$_any!}s~st8sf_congTK!uyY>machine_result01I!snY=!sn'stat!#JX>6modul!#WUw4Exec3evt!}ON5!sRG;branch_cond01!#8oH6bv_eqb!xk~!xk,1!#;ND2w0!#<_@6bv_!#_Ry!t~+<sf_!vi&pc!#QK<eqb!#V}76!#Z?$!tqw7ZBridgeBinr64!#j['_lit!t=~e:zr_mod_any!#G059SatDivModCZ!sM$!#Sw$!#UI'!#LDC5!#KqD1!#KqH5!sMI3!t?E7!~x=eqb_eq!#GH~!#GH&d!#B1x4Step@!#Fk&lit_self!ug<7add_0_r!#EtM1!#EI~!#EI+ddi!#5nS2!#d+;4neg!~095proj!#P?+4Bool!s'$=negb_true!#b'$!sb63no!#^]<7eqb_neqC:!#FN{!su&6mc_71c!#b|73and!#sfx!#Fk$7outside!~iF3!#6P;sym!#Es}C!{t'!#z1,!#8H<sub!xA=sub_0_r!yD6>!yD$fals!yE%!xc~!xc-ec!vVs!#V-/land_3!{#~!{#04!#5f{D!#<;'!xy'add!uM~!uM-6e4C3!#A'$7tactics<f_equal_help!#:LD4!zM=div_mo!{3>mul!sC=di!#X%<=mod_pos_b!#_u?:comparison!#_{=!sL/2!#4T7!#lZ$!#4Uw9LiaTuning9zify_don!#4[F7!#nR75False!#fm7!w|23".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.  (* [comment removed for export] *)
Open Scope bv_scope.

Definition memcpy_entry := 0x2a868%Z.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition memcpy_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (a0 a1 a2 : word) (src : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(bv_unsigned a0, bv_unsigned a0 + bv_unsigned a2)]%Z m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ rw_cells usegs m' (bv_unsigned a0) [CB (Z.to_nat (bv_unsigned a2)) src]
    /\ bytes_at usegs m' (bv_unsigned a1) src.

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
        F (Z_to_bv 64 pc) fc None mm (seg_rom usegs)).

  (* [comment removed for export] *)
  Definition INV (m1 : word -> option byte) (bs : list byte) (P : Z) : Prop :=
    bytes_at usegs m1 S src /\ u8arr usegs m1 D bs /\ copied src bs (Z.to_nat P) /\
    mem_inv usegs m1 /\ munch W m m1 /\ wmono usegs m m1.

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
    evt usegs POST (ST 0x2ac28 m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evt usegs POST (ST 0x2abfc m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evt usegs POST (ST 0x2abf4 m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evt usegs POST (ST 0x2aba8 m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evt usegs POST (ST 0x2a8d0 m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evt usegs POST (ST 0x2aba0 m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evt usegs POST (ST 0x2a8c8 m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evt usegs POST (ST 0x2ab14 m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evt usegs POST (ST 0x2a9e4 m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evt usegs POST (ST 0x2a9c4 m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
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
    evt usegs POST (ST 0x2a994 m1 x5 x6 x7 xa1 xa2 xa3 (Z_to_bv 64 15) x15 x16 x17 x28).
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
    evt usegs POST (ST 0x2a988 m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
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
    evt usegs POST (ST 0x2a90c m1 x5 x6 x7 xa1 xa2 xa3 (LW w) (Z_to_bv 64 17) x16 x17 x28).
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
    evt usegs POST (ST 0x2a8f0 m1 x5 x6 x7 xa1 xa2 xa3 (LW w) x15 x16 x17 x28).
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
    evt usegs POST (ST 0x2aa14 m1 x5 x6 x7 xa1 xa2 xa3 (LW w) (Z_to_bv 64 18) x16 x17 x28).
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
    evt usegs POST (ST 0x2aa00 m1 x5 x6 x7 xa1 xa2 xa3 (LW w) x15 x16 x17 x28).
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
    evt usegs POST (ST 0x2aaa8 m1 x5 x6 x7 xa1 xa2 xa3 (LW w) (Z_to_bv 64 16) x16 x17 x28).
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
    evt usegs POST (ST 0x2aa84 m1 x5 x6 x7 xa1 xa2 xa3 (LW w) x15 x16 x17 x28).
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
    evt usegs POST (ST 0x2a8dc m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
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
    evt usegs POST (ST 0x2a8b8 m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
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
    evt usegs POST (ST 0x2a8b0 m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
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
    evt usegs POST (ST 0x2a880 m1 x5 x6 x7 xa1 xa2 xa3 xa4 (Z_to_bv 64 1) x16 x17 x28).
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
    rw_cells usegs m D [CB (Z.to_nat n) junk] -> bytes_at usegs m S src -> mem_inv usegs m ->
    evt usegs POST (ST 0x2a868 m t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3).
  Proof using AB LEN SEP.
    ltac2:(KReplay.run1z (kr_t_F_memcpy ()) [] "#%>Wp%1p%2p%3p%4p%5p%6p'2g0000S10g000PS11g0013S12g001QS13Q!s%$g0026S14O1O1S15O1S16!s2%7O1g002[g004=S18p,1mg005]S19Q12Q!sh'Q!sW':O1S1;O1S1<p,2a0O2S1=g006GS1>g006gS1?g008Hg009iS1@Q19Q!sS%2O2S1AO1S1Bf0O2g00:IS1CQ1?O1O3O4g00:iQ!tS%!s\,1O2S1Dp,3srcO4S1Eg00<J!sM&O2S1Fg00=jQ!tM$?OS1Gg00?oS1HQ1HO2S1Ig00@MS1JQ!s9$Q!t~$@mS1KQ1=Q1AO2S1LO4Q1CQ1IO1O3S1M!t&%g00AJQ!s4%!s8$3S1Ng00Bj!tM+g00DO!s4&!sI'Og00Eo!u?+=Q1Bf5f4O6g00GYS1P!sA,f5!um$I7!uV%f6g00J\S1Qg00K:S1RQ1BQ1Rg00KYS1SQ1Rf0g00L3S1TQ1!s\&O2S1UO3i201npB012!sI$SQ!sV$!sg$UO3!s4$Hg00M>S1Vg00M[S1W!uu&Xg00N9S1YQ1UO1S1ZO3g00NYS1[!si$H!sr%O1Q1Y!so%O1!s?$Rg00O>!s9%Q1Yf1!sI$f0O1!t@&Rf1f0!st$O[!s1$2O3i211y!tw$1i221x!s1$2S1\!tz$Xg00P>!sv$R!wx'@Q1Hf0!sN%!tQ$HQ1VQ1Wf0O2!sd']g00PcQ1AQ1Ag00QPS1^!sO$AO2O<S1_Q1UQ1ZQ!s<&ZO2S1`O<g00Qj!vI'UQ1B!vI'!sR$XO3S1aQ!u}@\!t#'`!u6$]Q1AO1Q1_O<p,3LENO4S1bQ1ag00RQ!w#&cg00S6S1dQ1W!tZ&eg00SRQ!wZ+fg00T4g00TNS1gg00TiS1h!sF,i!tu'XQ1AO3O2Q1gQ1d!uw$WO2!sD-WO3O!}2$j!s5$Hg00UEg00UmS1k!~;$!~x&lQ1kQ!~<%!|h$nQ!t?&lO2Q!tz&mO2!s<%g00VKQ1l!s9$S1oO2pB1000!s+%S1p!sX'lO2S1qg00VhS1rg00WD!s]%f1O3pB0000i232Ha!x8$3S1sQ1qQ1r!sf'!t$/!sF$t!y,'>g00WhS1ug00XTg00Y@!uU%Yi!s-%ZR!s-%[!uZ&2g00[QS1v!s=%\:g00\YS1wO1O2O3Q!s?$Q1wO2!zq$]8O2!~u$u!{6%0!s0$g00]d!sg%^BS1xQ1Hf2O2f1g00^`S1y!y-$!~6$_>S1z!s5$g00_\S1{g00`@S1|!s;'`kS1}g00aJS1~Q1~g00ajS!}x$bJS21Q!sQ&Q1}Q!sG$Q!sB%nS22!tR%cYS23!u,$!u['S24g00d<S25Q!sA&4O2S26!tb$dcS27O7g00eCS28Q1~O1Q!t79Q!t2$Q26Q25Q24O4Q27O7O8g00ee!sW+20O2S29g00fGf0f2Q1^g00g9S2:g00gYS2;!zM%!s6$h9f0f2O2Q2;O3dg00he!tp$Wf1O3O4S2<i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!yT$7i284__x!~t%8!y?'SQ1H!#47$S2=!s5+2O3!yo-7!s+$8f0Q1Zf3f6O3i297__arith!t9$9i2:7__sat13!s7$:i2;!s7&4!s7$;i2<3z12!s3$<i2=3H!s3&=i2>4cstr!s4$>i2?4LEN0!s4$?O4Q1TQ17f6!z`$iD!#9206f5O6O6!zQ$k3S2>!#8{&Q1wO3Q1QQ11Q1<O1S2?g00lVS2@p,2a1g00n=S2A!#=`'g00neS2B!~P'2CO1S2DO1S2Eg00oJS2FQ2EQ1kQ!sK-Gg00omS2HQ2EQ2GO2O3S2IO2S2JO2Q2?!xJ$?f0g010`S2KQ1<g011FS2LQ1D!sX$S2MO2S2NO3i2@1b!wd$@Q1^Q2?Q2N!y5&?Q2NQ2NO3eg011dS2Og012LS2P!uD&138S2Q!to$<Q2IO3S2RO3S2Sg013cS2T!sN$!tt$IO3O6!s|'S!t#$?eO3g015LS2UQ18g0175p,2rap,2spp,2gpp,2tpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1p,1Fp,2fcp,2a0!t_$p,2a2!wz%p,1mOGS2Vg018\!tL:t0p,2t1p,2t2!t[0!sv12a3p,2a4p,2a5p,2a6p,2a7!u'Y2t3p,2t4p,2t5p,2t6OOp,1FQ!x=$Q!#8v%!s%$2B!s+&!s/%!s>5!s++!yW'WO1S2XO1S2YO1!s$%S2ZO1S2[!s4'\!s,%]!sF'O2S2^!vf$Q28Q2?O1S2_!#Et$1::S2`Q18O1Q2F!{B$:O1S2a!zu&!te+!s/2!sA+!s/%!s%+!s8&!{q$b!tU%cO1S2d!tZ+!u&+e!s95fQ2HQ2aQ2f!{~%gg01;bS2hQ2P!tm&!uv%i!tm$bO1S2j!sZ$!s7%e!#9q%2F!s8'B!sW$O1S2k!sN-d!sN'IO4S2!#=@$5O1S2mg01<NS2ng01=lS2o!{Y$!s+?g01>Y!vr&pg01?FS2qQ2?!xe%2Q2pO4S2rQ!s;'a5!s;&!s8+t2O2S2s!s{'p!s?+s7!sf+t!sV-gpO2S2u!tY1!s\-3!t/3a1O2!sN43s11!sO&O4S2vO4S2w!sY+raO2S2x!uk7!t8,a7!t83s!t872s9!t7-y!un,0O2S2z!u><!vG'S2{!s;%!#53$!sO4t4!sO+|O4O4O4Q2_!w{=!u6-6!u640!u688!u6+!tC,p!sP,!sV44!wH42!u/8!wp'!v8%}!sg,!xP$~!u4As2!t440O2S30!sQ43s10!wH,31!tO,1O2S3!u>=!z~+33!t3,4!uA8!ws+34!uF&35O4!#5K62BQ!#4H+S36O2S37!#4K%_p,1mQ!#4>%O7Q1^g01?hS38Q11Q2aO1S39O1S3:Q2qQ39Q2gO2S3!#AI%3:g01@JS3<Q18Q2^O2Q3;O3dQ1^Q2:g01ALS3=O2S3>!#Ax&1AlS3?Q2gO1Q3=!sR&38Q1Gg01BlS3@!#RV$3AO1S3B!tD$AQ1JQ!s?$Q2lQ2mO4O2S3C!tR&Bg01CXS3D!s{&CO3dg01DIS3E!vS$?g01EoS3Fg01G7S3GQ2n!wH1wQ!}0,yQ!|0,!{m&f!xU$HQ!{T%S3I!{W%35O4S3J!w9$!vo;O2i2A1tpB012A!#=a$f0O5Q1QQ1Hg01H>S3KQ1DQ2mO2S3L!s<&^S3M!vq$V!tzS!xk%!u$%NO2S3OQ!}[/!y:+!u#<3i2B1z!u#$BQ2U!tT'!tQTQ3LO2S3PO2!vV+QO4S3R!vY,S!tX>Q2FQ!#;Z4!#=P=!#=t>;!{`%T!{i'U!s,%V!#;V2!s$3S3W!#;f%3WO2O3S3Xg01J;S3Yg01JgS3Z!#;@%!#;[-!s~$!#;[,W!sA-T!sA,12!#<>$3[!#@-/!u;&6!tV1\Q2HQ3[Q3\!tV%]O4S3^Q2mQ2nQ!vg&2:!{R%KYS3_!wH$P!~i'WO2S3`O3S3a!~|7!#?54ZO1S3b!v07cO2S3d!#B75!s`&\O1S3eO1S3f!s[,gO2S3hn010!s#$20000S3i!#43;Q!#3v'3XO2S3j!#3v&Q!#3q$37O2Q3jO3dQ!#3a&Q3?Q3X!#3\/!#3D3!vP$!#3D$k!#3D&Q3D!s^&k!#3?$LFS3lQ2?Q3FQ!#32$!v~%f0!~A;!#[S$S3m!wI%Q!wD'g01MlS3nO3g01NQS3o!s>$7Q2QQ3[!s2$]O3O3Q!s?,!vt$!~j%pO3!vO-101Q3ig01O6S3qQ3aQ36Q3cQ3gQ2m!y0$]!#[b%3cO2!s1'gO2O9O4Q3aQ2:!#7<$!~y%r!vS'af0O3S3s!s3$sQ!#3}-!ym/f1Q3dQ!x13!#3I<C4KsalpB112Cf1!t;+Q2;O3!#]Z&!#[,,W!#d_$Q3`O2S3tO3S3udS3vQ3u!#6%$Q3!#Y,$!#9;%P`S3w!sZ'PO2S3x!uN%y!t0$!#4l$f1!#_J$6!tM'wQ3x!{r&z!sN$g01Q=S3{!t/$x!t/+Q3wf0!sO&|!sw/0Q3Lg01QYS3}!s1%SHS3~!#7f$Q1bQ1aQ1cQ1eQ1fQ!#]F+1ToS40!#84'41!#[b&DO2S4!#]2&!sB%3!s4&3LO2S44!#]'/45Q1nQ1pQ1sQ1t!#Zy&!#Zw&Q!#ZY%Q!#ZR'1U`S46!#Xi8!#Y$=g01VDS47!wk'S48g01VgS49Q!s<%!ty%:!#YH%!#Yu@4:g01WNS4;g01X5!s9$!t%%lO2Q1<O3!#Z7&7Q29Q2<!#Y/$!#X{$!#Xr$Q1g!#`Y%!tG%<Q1d!w7$oO2O2f!#W,$9!#Wz$!#Wo&D!#X$%!si%DS4=!#W|$!#Wu$!#Wm$!#We%3O2S4>!y=0L!uo&?!zo&!#Y~$g!y5,1!z,$4@!sF&SQ1Hf2f1O3S4A!wt'BQ!#ZL$!sX%2f1O2S4C!sX$S4D!sL%Q4D!sd&3f2O3S4E!s>%g01XX!t4%f1n20!},'1!}-$000i2E1m!zU$E!#jS$S4F!tv&4B!}-$E!s+$0S4G!zv$!#]:%S4!#\?%!u[&3S4IQ1Q!#90$Y8S4Jp,2a0Q2AQ2EQ!#YF%!#:`$E!v3$O3S4KO2O!#Y1-!#G1$!|4%@S4L!}j&1=!|a'?Q3N!sK/B!tA%!t9%4L!#YA$!#Gw%!sW%p!#V-&0O3e!#9d&=O2S4Mg01Z_!sA%1O6Q!#oo%!wv$Ng01\IS4OQ1=O1S4PO6Q2Og01\jS4Q!uP&!#Yy&4KO3O3S4Rg01]VS4S!sF&E!s@%6S4T!u3&4R!sA&?eO3S4U!#AN+!#@R&d!#@RL!#U-:!#<4+X!#<d34!#@93S4!#@%&4!w[&XQ2hQ4Q!#?w54V!#TT3XO1S4Y!sI&4Y!sD$4KO4S4Z!#?;%!#CxI30!#Ce&4[!#G=,4\!#Yu9!#>m1!#?J+S4]O1S4^!uY+2S4_!#>_E4XO2S4`O2S4aQ!#>b/dO2Q4`!#>b24!#>b'S4b!#>e8!uz$O4O2S4c!#>e-!sa$4c!sa$dQ!#J|&!#>f,!#J&$!u,;!#>g%A!ye'!#J#&2?Q!#cx$0Q!#bq1!#>N&LQ1=!#bg$4eO2S4f!|z'!#bb%4f!#bb'4fQ4f!|A$OQ!#bX$0Q2RO3S4gQ!#b@$0!#b@34gQ4f!{C%!{@,!x0&!uC9!{@E!#E#2!s2+cO1S4h!{55i!s95j!{H'j!{H%kQ!#]-'!#\[+!t#%!#`9$4lO1S4mO1S4n!{e-i!{e0!{]+1kQ!tW$!#]-'4o!{b7!s+5!#\J%!w=%!#Ug$sQ!#[x$uQ2vO4Q2xQ!{u/!#TD9!{S,S4pO2S4q!{VGkO2S4r!#G714_O2Q4r!{S4k!#G7@!uh$!{P%s!{P0kO1Q4s!su$!{M4!v<D3H!v48S4t!v78!um;!|>,gQ4f!#S=+Q3K!{v$mO2S4u!s7$!#S3:!tl8O!wzM!ti<3!#S#?!yI=!xs%4uO2S4v!yTJS4w!t[>!#S/A!}8+!#9a1!}Y2!#7@4!s/%4m!z]%x!}P1y!s3/zO1!s$AS4{!~$'{!~$%|Q3Yg01_?!}J'!}e/z!#SE;!tF$!sA&!#S=-!uU8!u1%!tZ5}!#SQ%4}!tZ%~O4S50!~X&!w1&!#SQ&`1S51!#O6%4vQ3`O3O1S52!#mn8!#5G/[!t<$5!sV$4O1S55!tS-56O2S57!sm94]!sP/8O2S59!#SA15:!#30F|O2S5;!#302qO2Q5;!#303|!#30@!v@$O4O2S5<!#30/|O1Q5<!su$!#S<0!vi%!#S<B!#S9%!w+0nO3O1!#Rs%4q!#S4+4~!#S4,4qQ!#S%55:Q3qQ52Q4pQ56Q58!#R|%4~!#Q+%56!#R|'58!#R|%52!u{$!#Rr&52f0O3S5=!s3$=!#3d/!y6/f1Q57Q!wb3!#Rr<F4Kd!#Rr%F!#Rr'5!$#1$Q!#RJ9!v7$!#RH&4vO2S5>f0O2O1S5?!#RJ=!s]%5>!#I%$1S5!#Kp%!#RJ$5>!t/1|O1S5A!#RH04uQ3}!s+$~!#6l$!#R>:Q40!#75'5B!#R9&=O2S5CQ!#R-'4u!$0015DQ4=i2G!#Nf%6pB212G!#Nc?5E!uV24u!#In$5FO1S5G!#Mq$5Hg01`OS5IQ5!u[+F!{B$S5J!#N5%5JQ5H!#N%'`jQ5FO1f0O4Q5!$;o'!#OU&4@!sc$g01aKS5KQ4AO1!u;'LQ5KQ2=O!x='4C!t7&M!t7'MQ5KQ4E!sY'g01ad!#O?>!{}%!s+$2S5N!t[&5L!yN$1!s+$2S5O!wh%!#O:%5PQ5KQ!#O=$!v2%3S5QO1g01bEp,1mfKQ1Wp!#|l/0!#}A4a4Q4vp!#|y-t3g01cnS5RQ1E!v0$!$=T-KO4S5SQ1gQ!$'['KQ1@Q1WO!td$T!sX$F!s+$NQ1OO2S5UO2S5VO2S5WO2fIQ5RQ5SQ5WfE!s1$TQ5VfDQ5RQ1FQ5UfH!s1$NQ1O!#77$dIQ1M!{u%!{m$!~&$38Q17O1!u_$1O1O2!$6U$!vb'XfF!#iw$O4O4S5Y!{/=1Q!#YY0p-0!s%/!wR$!#Yk2xQ1Hf1O2S5Z!#Yp&Q1{!#X_7!#Z&8g01ekS5[!sB7f3O6!s]:Q!sX:4!sXT5!sXT6!sX=!#[R@8Q4;Q26O!#[8$S5\!t0;7O6O7!s$'S5]Q!$7Q&!tE]48!tE+^Q5\O7O8!#\_:!yP$7i2H4__p!}B%Hi2I4__p!#:U$Ii2J4__p!#6,$Ji2K4__p4!s4$Ki2L4__p5!s4$L!yZ7gf1Q1gf2Q1gf3Q1gf4!$@L&W!~w$5O2!s$'!s?+!#5@%_!sM&!z0$`!$>Z/!$7i$H!s+$I!s+$J!s+$K!s+$Lf0Q1hQ1AQ1oO2S5a!so$L!s4&bQ5C!s7$KQ1DQ1AO2!s?&cQ42Q1Ap,2ABO7!#_P4S5d!#_H%5e!#7c:!#[U&D!#9l&?p,2a1Q3N!#9f&g01fOS5f!#GI+1DO2p!$5N%fkS5g!s3$O1O4!tr'!v,$hQ4OQ1DO1O6S5i!t7'A!t702!t7-Q!t20A!t2%2Q!t,%2!$@F$1hZS5j!$Dx&S5kg01i7Q1A!t4%l!#]t4!#S]$!t444M!s?%!t+%0!u3$4NQ4PO6S5mOC!v<$Fi2M1H!s1$M!s7%!s+4M!s|$F!#>p+3=!#>p>?!sF$!#>V9!#:j$!#>F6A!s]/0Q4uQ!#<^-G!#:v%nQ5IQ5n!#<F+!#<b$o!#;5&oQ5n!#;0'iX!#<F,oQ4FQ4GQ5PQ5Qg01j:!#:8`Q!#7p=5BQ5DQ!zP&!#?;;Q5iQ5lQ!wQ,!wLGn0112@01!#EG$f0O1!sJ-@OBQ4eg01kcS5pQ1=O1O6OBi2N3sfE!sI$NOB!s-%!s+$C!tA-C!s81012C!w,&3a!xaA3y!xa>3z!xa/!#oM/|!xa13LQ!#i~,4!y^%Q5NQ5OQ4HQ5KQ4IO1!#d'4h!#}W[!#Q9:!s;&;!#Lu+qO1!s$AS5r!#Ps%5rO2O3S5sQ3YQ!#}8'1kQ2DO1!#P[+!sy$!#Pv81:!sA%S5t!#Py+4xO1S5u!#PL%5u!sG%vO4S5w!#|w5!#L>$!#4-%`O3S5x!#|i813Q54!u@1yO2S5z!sU6!#|B,5{O2S5|!#P#2}!#P#E5sO2S5~!#|B2hO2Q5~!#P#25s!#P#Aw!#P#&60!#P#-!s^$60!#P#%!#{b0!v4&n!#{A+h!#OL+5v!#{Z-h!#OL7}Q3qQ5xQ3gQ5yQ5{!#OL%5v!#OA&y!#OL+{!#OL&xQ!#OL/xf0O3S61Q2:Q61!#{@>5zQ!w/3!#OL<O2K!#<}$O!#OJ+x!#OJ@3wQ1Af0O2S62!#z^@!#:2&63!sx%4FQ4Gf0!s>%f1O3S64Q!#|B%!sQ$3S65Q4TQ!#nr55z!}m84XQ!#lr'!#l4>!#Wv-O2S66!z7:!#k\15z!#k\'4bQ!#je>!sx;!#je6g01mFp,1mfH!#9EHp!$JT3t3Q!#LT8HO4S67!#LT/H!#LT,68Q5VO2S69O2fFQ5RQ67Q69fB!s1$8Q5VfA!#L>+E!#L>+5XfC!#K^+!#:i<!#B>$!#:]@!#9J/O!#9J,O!#9D,O!zM,!#9D?62!#9D=63!#8d-64Q5KQ65O1!#o/%!#y5$1!#y50kQ14!#6x%!s4+O2O3S6:O2S6;!#oZ6!#Ck%!sS'S6<O2S6=!#o_16=!#o_'6=Q6=!#o_%!#x9$1!#x9+6:O3S6>O3S6?Q!#x7$1Q2E!s>$!#om'6!sk$!#om1!|;'|!#omU!#;#:2BQ2YO1S6@O!#:c26A!s95B!#:v%6B!vS%C!#x7/!}M%4lO1!#:{-!sn$!#:{+!$Mb-!tD$2O3Q6:O4S6D!#oZ/!$<M$!#i'%}Q!$FQ'31Q!$EM'!$E2&!wD%!$Dm'6EO4S6F!#3892BQ3eO1S6GO!#3;,H!#:LE6CO2S6I!#:L15|O2Q6I!#:L26C!#:L@!ue$!#:L$J!#:L-!s^$6J!#oW>!v9J3H!v1+!#m[%!u\;!#4w'!z7$!#x\,4JQ3nQ!{~:!{x,K!$&P'6L!#y>&!|J+W!sf$O2Q6!$&<%Q6K!|:,KQ6K!$&6,KQ3t!sV&g01no!se+6!|\%!t]$!|L$MQ4SQ3n!|J5MQ6K!|J3!x{&!uv9!#y9G!$BH%6N!{|5O!{|'O!{|%P!{|0!#mg-!sd$2O3Q5t!{Z&Q!#x6P!vX$!#u$76RQ2xQ3Q!#qc$!{h%Sp!#x<8!{`1T!{`GPO2S6U!{`26HO2Q6U!{`4P!{`BQ!{`+V!{`0PO1Q6V!#x9D!#wd$!ub/!xL%T!{DCMQ6K!{D$!#?n1!vH&!sg9!#?n/!tU/!w9%!#uv&!tU+!#@27!#@8%3!yT22S6W!#@<H6T!#@<C!tj5!$OF&!vA,W!#@XN20]Q1Bp,1mfJ!#@[4Q6=!#@^5!#f//22FS6XQ1!$y9$@Q1@Q5kQ1A!#G7%1R!#TZ%1@O2!#?];!$>g/!#c}4!#cs,!$>I@22cQ!$pS$48O3Q25!#a5+!#_d@!#?v%1HQ5j!$B+%f0O3!#^$$f0Q1A!#T$%!#\}/!#Ab:O8!#Cd9JO4S6Y!#Cd/J!#Cd-Z!#Cd%[O2!#h[$6YQ6[!#hq$!sC$fC!#Cd+G!#Cd/E!#CdE!#hA3g023F!$Cq&!#lD+2mQ1WO3O1!s6&1DQ1Kg023gQ2mg024D!sZ'O2Q3LO!$r;'g024a!$E7&^g025Hg025nO2Q4<eO3Q1gQ44Q1hQ3L!sf&g026Tg027!$EI+6\eQ6\!#j,E!#i{Cg028X!#fAT!$w'$!#fA'O6!#g7'!#k29!#gYD5^!#g\D9!zl,O7O8!#gXB!s+$H!s+$I!s+$J!s+$K!s+$!#g07SQ1H!{D%3g029<!}Q'!#gC2f5Q1gQ5`f6!#gA05_!$FX$f!s8$!#v_-!#g9I5aQ!#f{$!#fh&f>!#fj$8!|k%!t3'iO2ei2P2H!}'%Pi2Q2H!$G`$Q!s+$M!}=4D!}C;!#L#'Q!#4U$!#@G&O1S6]Q6]Q6<Q1KQ5h!#@|+!#4j%2?!v?&6]!#4j~!#4j&9YS6^!#4m&!#4@$!#B]+_!#4}$!sG%!sM,8O3Q6_!$K\'!#5;J1Kf0!ue/K!s8&WO2!#MI-!#5U+D!#5UPOE!#P2&!s-3!s+$!#PB;!#cu9!sJ%@!sj&!#cLA!sj:C!sj'Q2MQ5p!#l5%!te'i2R2CP!s2$Ri2S3DST!s3$Si2T2W!t:%Ti2U2MU!s2$Ui2V2M!},%Vi2W3SRC!s3$Wi2X4DST!#x^$Xi2Y4junk!s4$Yo").
Qed.
End Proofs.

Lemma memcpy_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (src junk : list byte),
  bytes_at usegs m (bv_unsigned a1) src ->
  length src = Z.to_nat (bv_unsigned a2) ->
  rw_cells usegs m (bv_unsigned a0) [CB (Z.to_nat (bv_unsigned a2)) junk] ->
  (bv_unsigned a1 + bv_unsigned a2 <= bv_unsigned a0 \/ bv_unsigned a0 + bv_unsigned a2 <= bv_unsigned a1)%Z ->
  mem_inv usegs m ->
  evt usegs (memcpy_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 src m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x2a868) fc None m (seg_rom usegs)).
Proof.
  intros until junk. intros SRC LEN DST SEP MI.
  eapply memcpy_body; try eassumption.
  pose proof (rw_cells_bound _ _ _ _ DST) as B. cbn [cells_size csize Nat.add] in B.
  pose proof (bytes_at_bound _ _ _ _ SRC) as B2.
  pose proof (bv_unsigned_in_range 64 a2) as R. unfold bv_modulus in R. cbn in R. cbn. lia.
Qed.
