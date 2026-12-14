(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]





















 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import STRW_tac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_F_memcpy () := KReplay.lz_vm "#$+:I47Corelib4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K!si+7Numbers7BinNums1N02!sD=8positive!sKI3C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees3Lib4Step8rw_cellsC:!sqZ4D17b2DU5DUImg5psegsC!vA@;bv_unsignedK!w3A2I!uX_5Cells4cell00K!spk5C56Stdlib6ZArith6BinInt1Z6to_nat!uJB1!w|`3Mem8bytes_at!spd7mem_inv!so`5Frame:munch_refl!|P=prod00I!|,=Z!|K/!sd81!wE<3add!u?f5!u?$!v0gwmono!v0$!teg!st$!x`aArrAu8arr_of_!~X+!syc5!sy$!sm\6Common6StrFun8copied_0C!xu15Logic8eq_ind_r!yy<3nat!yx/!sc-2eq0!s}3!s_,6lengthC4!yt&9micromega;ZifyClasses;rew_iff_rev!zG=max!#8Q=Z!{&>6of_nat!tTB5mkrel!v@87iff_sym!t034Znat5Nat2Z7inj_iff!t3Eapp!sK68ZifyInst@!t{%_!#5M$_eqK!w=;1!t:B7!vu&!u+>9is_nonneg!v[<2le!sB<8max_spec!y19or!yK:3and00!tA>t!sB<>pow_po!u,'!y$@2!yc=pow!th84True!ti>:pow!tI&!|<<:comparison!sp>7!sL%eI!x35:ZM!x>,!s\$!~Y$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!wS@3!t6K2K!#45?!sEB1!vBN!sR76VarMap1t!u#8!sD,2!sD@1I!sD?!x675Tauto8GFormula08I!vMC7!sQ'0C!su;5eKind!#>x<uni!t\?4kind!vD8!t|34K!t|L1!y]>5PExpr!zzF3Op2!z-/!uO8!sF=6option02!vX<8B!t~&C!ye@CZ!sT$Checker_sou!w5?bool!#Bi>!sF$1!t@A=!t@0C!y}<4find!#>}iB!#@d&_CB_!#=h%!t$i6!#@#$!#Ad_8PropExec6v_andi!#M>@9bv_!#M<2!#Os<1K!#QNC1!t>ADZ_to_bv_obligation_!sYB7!sY&!#91;4land!sjBbv_wrapC4ELinuxProcessSemantics5Riscv3Sem5alu64K!sN@5Instr5aluop0:!szA7Prelude4sext!xGi8alu!xI%!su`StepFast;sf_evt_step!#TPc8F_memcpy;!s,%_post!#K`e3mkR!v\i7seg_rom!xQHinstr08!tH`6MState2MSK!y@Itree02!sSO!#8%D1I!sHC0!{-;?!s<2>!tO$!sE+:fetch_word!#7qA2!t0Z8is_ecallI!wyM0!}LBDecodeC:d!s-$_any!|[i8sf_congTK!ubY>machine_result01I!snY=!sn'stat!#I8>6modul!#UJ`4Exec3evt!|bN5!sRG;branch_cond01!#6gH6bv_eqb!x=q1!#9/D2w0!#9z@6bv_!#\+b!tg+<sf_!v;&pc!#O><eqb!#Tp76!#X2$!tZ`7ZBridgeBinr64!#eD'_lit!s~h:zr_mod!}R$!#C^49SatDivModCZ!sM$!#Q<$!#Rf'!#HrC5!#HGD1!#HGH5!sMI3!t?E7!}]=eqb_eq!#?~M1!#]s;trans!#?qnd!#?qa!#;h%=!#DJ&plus0!~~T2!#_];4neg!{n95proj!#K%+4Bool!s'$=negb_true!#]\$!sb63no!#Z6<7eqb_neqC;!#B/j!sd&6mc_71c!#^D73and!#lia!#BL$7outside!|UF3!#3f;sym!y+gC!y+'!#r0,!w==add_0_r!#5h<sub!sd=sub!sd$!x~5>!x~$fals!y#%!xExec!vO\!#PV1land_3!z;z4!#3Bh6v!#3@d4StepD!#9q'!yA'!#<Ub!z9&6w0_lit!vex6e4C3!#>m$7tactics<f_equal_help!#8{D4!{-=div_mo!|5=3mul!sC=di!#Sr<=mod_pos_bound!sMAneg!sM25!u>$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#5O7!#hu$!#5P`9LiaTuning9zify_don!#5VF7!#jV75False!#b&7!x423".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

(* unused in this slice, removed at assembly: memcpy_entry *)
(* ================================================================= *)
(** ** Specification *)
(* ================================================================= *)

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
  (* varying: t0 t1 t2 (x5-x7), a1..a7 (x11-x17), t3 (x28) *)
  Notation ST pc mm x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 :=
    (MS (mkR ra sp gp tp x5 x6 x7 s0 s1 a0 x11 x12 x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None mm (seg_rom psegs)).

  (** the bundle of memory facts threaded through the lemmas *)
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

  (** the return: everything copied *)
  Ltac fin :=
    lazymatch goal with
    | DST : u8arr _ ?m1 _ ?bs, CP : copied _ ?bs (Z.to_nat ?P) |- _ =>
        let E := fresh "E" in
        pose proof (copied_all _ _ _ CP ltac:(lia)) as E; rewrite E in DST; clear E CP;
        apply rw_cells_of_u8arr in DST; rewrite LEN in DST
    end;
    finish2.

  (** apply a block lemma: INV bundle, arithmetic side conditions, register-form equations *)
  Tactic Notation "use" uconstr(L) :=
    eapply L; first [ inv_tac | idtac ]; try (f_equal; lia); try lia;
    try (rewrite ?unsigned_lit by lia; Z.div_mod_to_equations; lia);
    try (rewrite ?Z.add_0_r, ?Z.sub_0_r; symmetry; apply Z_to_bv_bv_unsigned).

  (**        : the last 0-3 bytes.  a1 = S + P, a3 = D + P, a2 = r with P + r mod 4 = n. *)
  Lemma mc_a8c : forall m1 bs (P : Z) (r : word) xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (P + bv_unsigned r mod 4 = n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST (addr! (AddrU.f_memcpy + 0x3c0)) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P r xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28 I HP Hr -> ->; open_inv I.
    pose proof (bv_unsigned_in_range 64 r) as Rr. unfold bv_modulus in Rr. cbn in Rr.
    zstep. rewrite land_bit_2 by lia.
    zstep. if_cases K2; zify_cond K2.
    - (* two bytes *)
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

  (**        : copy 4 bytes bytewise, then the tail.  P + 4 + r mod 4 = n. *)
  Lemma mc_a60 : forall m1 bs (P : Z) (r : word) xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (P + 4 + bv_unsigned r mod 4 = n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST (addr! (AddrU.f_memcpy + 0x394)) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P r xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28 I HP Hr -> ->; open_inv I.
    pose proof (bv_unsigned_in_range 64 r) as Rr. unfold bv_modulus in Rr. cbn in Rr.
    window P 4%nat HW.
    ld1 HW 0%nat. ld1 HW 1%nat. ld1 HW 2%nat. ld1 HW 3%nat. zstep. zstep.
    st1 HW 0%nat. st1 HW 1%nat. st1 HW 2%nat. st1 HW 3%nat. zstep.
    use (mc_a8c _ _ (P + 4)%Z).
  Qed.

  (**        : test bit 2.  P + r mod 8 = n. *)
  Lemma mc_a58 : forall m1 bs (P : Z) (r : word) xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (P + bv_unsigned r mod 8 = n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST (addr! (AddrU.f_memcpy + 0x38c)) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P r xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28 I HP Hr -> ->; open_inv I.
    pose proof (bv_unsigned_in_range 64 r) as Rr. unfold bv_modulus in Rr. cbn in Rr.
    zstep. rewrite land_bit_4 by lia.
    zstep. if_cases K; zify_cond K; destruct (Z.ltb_spec0 (bv_unsigned r mod 8) 4) as [Hl|Hl]; try (exfalso; cbn in K; lia); try (lazymatch type of Hl with not _ => apply (proj1 (Z.nlt_ge _ _)) in Hl end).
    - use (mc_a8c m1 bs P).
    - use (mc_a60 m1 bs P).
  Qed.

  (**        : copy 8 bytes bytewise, then        .  P + 8 + r mod 8 = n. *)
  Lemma mc_a0c : forall m1 bs (P : Z) (r : word) xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (P + 8 + bv_unsigned r mod 8 = n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST (addr! (AddrU.f_memcpy + 0x340)) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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

  (**        : test bit 2 (other copy).  P + r mod 8 = n. *)
  Lemma mc_734 : forall m1 bs (P : Z) (r : word) xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (P + bv_unsigned r mod 8 = n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST (addr! (AddrU.f_memcpy + 0x68)) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P r xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28 I HP Hr -> ->; open_inv I.
    pose proof (bv_unsigned_in_range 64 r) as Rr. unfold bv_modulus in Rr. cbn in Rr.
    zstep. rewrite land_bit_4 by lia.
    zstep. if_cases K; zify_cond K; destruct (Z.ltb_spec0 (bv_unsigned r mod 8) 4) as [Hl|Hl]; try (exfalso; cbn in K; lia); try (lazymatch type of Hl with not _ => apply (proj1 (Z.nlt_ge _ _)) in Hl end).
    - use (mc_a60 m1 bs P).
    - zstep. use (mc_a8c m1 bs P).
  Qed.

  (**        : test bit 3.  P + r mod 16 = n. *)
  Lemma mc_a04 : forall m1 bs (P : Z) (r : word) xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (P + bv_unsigned r mod 16 = n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST (addr! (AddrU.f_memcpy + 0x338)) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P r xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28 I HP Hr -> ->; open_inv I.
    pose proof (bv_unsigned_in_range 64 r) as Rr. unfold bv_modulus in Rr. cbn in Rr.
    zstep. rewrite land_bit_8 by lia.
    zstep. if_cases K; zify_cond K; destruct (Z.ltb_spec0 (bv_unsigned r mod 16) 8) as [Hl|Hl]; try (exfalso; cbn in K; lia); try (lazymatch type of Hl with not _ => apply (proj1 (Z.nlt_ge _ _)) in Hl end).
    - use (mc_734 m1 bs P).
    - use (mc_a0c m1 bs P).
  Qed.

  (**        : test bit 3 (other copy).  P + r mod 16 = n. *)
  Lemma mc_72c : forall m1 bs (P : Z) (r : word) xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (P + bv_unsigned r mod 16 = n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST (addr! (AddrU.f_memcpy + 0x60)) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P r xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28 I HP Hr -> ->; open_inv I.
    pose proof (bv_unsigned_in_range 64 r) as Rr. unfold bv_modulus in Rr. cbn in Rr.
    zstep. rewrite land_bit_8 by lia.
    zstep. if_cases K; zify_cond K; destruct (Z.ltb_spec0 (bv_unsigned r mod 16) 8) as [Hl|Hl]; try (exfalso; cbn in K; lia); try (lazymatch type of Hl with not _ => apply (proj1 (Z.nlt_ge _ _)) in Hl end).
    - use (mc_a0c m1 bs P).
    - use (mc_734 m1 bs P).
  Qed.

  (**        : copy 16 bytes bytewise, then        .  P + 16 + r mod 16 = n. *)
  Lemma mc_978 : forall m1 bs (P : Z) (r : word) xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (P + 16 + bv_unsigned r mod 16 = n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST (addr! (AddrU.f_memcpy + 0x2ac)) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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

  (* ---------------- aligned destination: word copies ---------------- *)

  (**        : bit 2 by one lw/sw, then the tail.  P + r mod 8 = n. *)
  Lemma mc_848 : forall m1 bs (P : Z) (r : word) xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (P + bv_unsigned r mod 8 = n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST (addr! (AddrU.f_memcpy + 0x17c)) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P r xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28 I HP Hr -> ->; open_inv I.
    pose proof (bv_unsigned_in_range 64 r) as Rr. unfold bv_modulus in Rr. cbn in Rr.
    zstep. rewrite land_bit_4 by lia.
    zstep. if_cases K; zify_cond K; destruct (Z.ltb_spec0 (bv_unsigned r mod 8) 4) as [Hl|Hl]; try (exfalso; cbn in K; lia); try (lazymatch type of Hl with not _ => apply (proj1 (Z.nlt_ge _ _)) in Hl end).
    - use (mc_a8c m1 bs P).
    - window P 4%nat HW. ld4 HW 0%nat q0. zstep. st4 HW 0%nat. zstep. zstep.
      use (mc_a8c _ _ (P + 4)%Z).
  Qed.

  (**        : 8-byte word copy if r >= 8, then        .  a2 = r = n - P < 16. *)
  Lemma mc_828 : forall m1 bs (P r : Z) xa1 xa2 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (P + r = n)%Z -> (0 <= r < 16)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa2 = Z_to_bv 64 r -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST (addr! (AddrU.f_memcpy + 0x15c)) m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P r xa1 xa2 xa3 x5 x6 x7 x14 x15 x16 x17 x28 I HP Hr Rr -> -> ->; open_inv I.
    zstep. zstep. if_cases K8; zify_cond K8.
    - use (mc_848 m1 bs P (Z_to_bv 64 r)).
    - window P 8%nat HW. ld4 HW 0%nat q0. ld4 HW 4%nat q1. st4 HW 0%nat. st4 HW 4%nat. zstep. zstep.
      use (mc_848 _ _ (P + 8)%Z (Z_to_bv 64 r)).
  Qed.

  (**        : the 16-byte word loop (do-while), a4 = 15, a2 = n - P >= 16. *)
  Lemma mc_7f8 : forall (K : nat) m1 bs (P : Z) xa1 xa2 xa3 x5 x6 x7 x15 x16 x17 x28,
    Z.to_nat (n - P) = K -> INV m1 bs P -> (0 <= P)%Z -> (16 <= n - P)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST (addr! (AddrU.f_memcpy + 0x12c)) m1 x5 x6 x7 xa1 xa2 xa3 (Z_to_bv 64 15) x15 x16 x17 x28).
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

  (**        : aligned destination path entry; a2 = n - P. *)
  Lemma mc_7ec : forall m1 bs (P : Z) xa1 xa2 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P <= n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST (addr! (AddrU.f_memcpy + 0x120)) m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P xa1 xa2 xa3 x5 x6 x7 x14 x15 x16 x17 x28 I HP -> -> ->; open_inv I.
    zstep. zstep. if_cases K16; zify_cond K16.
    - use (mc_828 m1 bs P (n - P)%Z).
    - zstep. use (mc_7f8 (Z.to_nat (n - P)) m1 bs P).
  Qed.

  (* ---------------- misaligned destination, n >= 32: shift/merge loops ---------------- *)
  Notation LW w := (sext 64 (bv_extract 0 32 (le_bytes_to_word w))).

  (** case d mod 4 = 2.         : loop head; a1 = S + P + 14, a2 = n - P >= 18, a3 = D + P,
      a4 = the word src[P-2, P+2), a5 = 17. *)
  Lemma mc_770 : forall (K : nat) m1 bs (P : Z) (w : list byte) xa1 xa2 xa3 x5 x6 x7 x16 x17 x28,
    Z.to_nat (n - P) = K -> INV m1 bs P -> (2 <= P)%Z -> (18 <= n - P)%Z ->
    w = firstn 4 (skipn (Z.to_nat (P - 2)) src) ->
    xa1 = Z_to_bv 64 (S + P + 14) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST (addr! (AddrU.f_memcpy + 0xa4)) m1 x5 x6 x7 xa1 xa2 xa3 (LW w) (Z_to_bv 64 17) x16 x17 x28).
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

  (** case 2 head,        : a4 = the word src[P, P+4), a1 = S + P, a2 = n - P >= 32, a3 = D + P. *)
  Lemma mc_754 : forall m1 bs (P : Z) (w : list byte) xa1 xa2 xa3 x5 x6 x7 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (32 <= n - P)%Z ->
    w = firstn 4 (skipn (Z.to_nat P) src) ->
    xa1 = Z_to_bv 64 (S + P) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST (addr! (AddrU.f_memcpy + 0x88)) m1 x5 x6 x7 xa1 xa2 xa3 (LW w) x15 x16 x17 x28).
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

  (** case d mod 4 = 3.         : loop head; a1 = S + P + 15, a2 = n - P >= 19, a3 = D + P,
      a4 = the word src[P-1, P+3), a5 = 18. *)
  Lemma mc_878 : forall (K : nat) m1 bs (P : Z) (w : list byte) xa1 xa2 xa3 x5 x6 x7 x16 x17 x28,
    Z.to_nat (n - P) = K -> INV m1 bs P -> (1 <= P)%Z -> (19 <= n - P)%Z ->
    w = firstn 4 (skipn (Z.to_nat (P - 1)) src) ->
    xa1 = Z_to_bv 64 (S + P + 15) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST (addr! (AddrU.f_memcpy + 0x1ac)) m1 x5 x6 x7 xa1 xa2 xa3 (LW w) (Z_to_bv 64 18) x16 x17 x28).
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

  (** case 3 head,        . *)
  Lemma mc_864 : forall m1 bs (P : Z) (w : list byte) xa1 xa2 xa3 x5 x6 x7 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (32 <= n - P)%Z ->
    w = firstn 4 (skipn (Z.to_nat P) src) ->
    xa1 = Z_to_bv 64 (S + P) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST (addr! (AddrU.f_memcpy + 0x198)) m1 x5 x6 x7 xa1 xa2 xa3 (LW w) x15 x16 x17 x28).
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

  (** case d mod 4 = 1.         : loop head; a1 = S + P + 13, a2 = n - P >= 17, a3 = D + P,
      a4 = the word src[P-3, P+1), a5 = 16. *)
  Lemma mc_90c : forall (K : nat) m1 bs (P : Z) (w : list byte) xa1 xa2 xa3 x5 x6 x7 x16 x17 x28,
    Z.to_nat (n - P) = K -> INV m1 bs P -> (3 <= P)%Z -> (17 <= n - P)%Z ->
    w = firstn 4 (skipn (Z.to_nat (P - 3)) src) ->
    xa1 = Z_to_bv 64 (S + P + 13) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST (addr! (AddrU.f_memcpy + 0x240)) m1 x5 x6 x7 xa1 xa2 xa3 (LW w) (Z_to_bv 64 16) x16 x17 x28).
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

  (** case 1 head,        . *)
  Lemma mc_8e8 : forall m1 bs (P : Z) (w : list byte) xa1 xa2 xa3 x5 x6 x7 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (32 <= n - P)%Z ->
    w = firstn 4 (skipn (Z.to_nat P) src) ->
    xa1 = Z_to_bv 64 (S + P) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST (addr! (AddrU.f_memcpy + 0x21c)) m1 x5 x6 x7 xa1 xa2 xa3 (LW w) x15 x16 x17 x28).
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

  (**        : misaligned destination with n - P >= 32: load the first word and dispatch on a5 = d mod 4. *)
  Lemma mc_740 : forall m1 bs (P : Z) xa1 xa2 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (32 <= n - P)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST (addr! (AddrU.f_memcpy + 0x74)) m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P xa1 xa2 xa3 x5 x6 x7 x14 x15 x16 x17 x28 I HP Hr -> -> ->; open_inv I.
    window P 4%nat HW. ld4 HW 0%nat q0.
    zstep. zstep. if_cases K3; zify_cond K3.
    - use (mc_864 m1 bs P q0). by_win HW 0%nat.
    - zstep. zstep. if_cases K2; zify_cond K2.
      + use (mc_8e8 m1 bs P q0). by_win HW 0%nat.
      + use (mc_754 m1 bs P q0). by_win HW 0%nat.
  Qed.

  (**        : misaligned destination: size dispatch.  a2 = n - P. *)
  Lemma mc_71c : forall m1 bs (P : Z) xa1 xa2 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P <= n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST (addr! (AddrU.f_memcpy + 0x50)) m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P xa1 xa2 xa3 x5 x6 x7 x14 x15 x16 x17 x28 I HP -> -> ->; open_inv I.
    zstep. zstep. if_cases K32; zify_cond K32.
    - use (mc_740 m1 bs P).
    - zstep. zstep. if_cases K16; zify_cond K16.
      + use (mc_978 m1 bs P).
      + use (mc_72c m1 bs P).
  Qed.

  (**        : after the source-alignment loop: dispatch on the destination alignment. *)
  Lemma mc_714 : forall m1 bs (P : Z) xa1 xa2 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P <= n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST (addr! (AddrU.f_memcpy + 0x48)) m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P xa1 xa2 xa3 x5 x6 x7 x14 x15 x16 x17 x28 I HP -> -> ->; open_inv I.
    zstep. zstep. if_cases Kal; zify_cond Kal.
    - use (mc_7ec m1 bs P).
    - use (mc_71c m1 bs P).
  Qed.

  (**        : the source-alignment byte loop.  a1 = S + P, a2 = n - P > 0, a3 = D + P,
      a4 = S + P + 1, a5 = 1. *)
  Lemma mc_6e4 : forall (K : nat) m1 bs (P : Z) xa1 xa2 xa3 xa4 x5 x6 x7 x16 x17 x28,
    Z.to_nat (n - P) = K -> INV m1 bs P -> (0 <= P < n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    xa4 = Z_to_bv 64 (S + P + 1) ->
    evt psegs POST (ST (addr! (AddrU.f_memcpy + 0x18)) m1 x5 x6 x7 xa1 xa2 xa3 xa4 (Z_to_bv 64 1) x16 x17 x28).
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

  (** the whole function *)
  Lemma memcpy_body : forall junk,
    rw_cells psegs m D [CB (Z.to_nat n) junk] -> bytes_at psegs m S src -> mem_inv psegs m ->
    evt psegs POST (ST AddrU.f_memcpy m t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3).
  Proof using AB LEN SEP.
    ltac2:(KReplay.run1z (kr_t_F_memcpy ()) [] "#%A<p%1p%2p%3p%4p%5p%6p'2g0000S10g000PS11g0013S12g001QS13Q!s%$g0026S14O1O1S15O1S16!s2%7O1g002[g003fS18p,1mg0053S19Q12Q!sh'Q!sW':O1S1;O1S1<p,2a0O2S1=g005]S1>g006=S1?g007Gg008QS1@Q19Q!sS%2O2S1AO1S1Bf0O2g0091S1CQ1?O1O3O4g009QQ!tS%!s\,1O2S1Dp,3srcO4S1Eg00:[!sM&O2S1Fg00;dQ!tM$=2S1Gg00=RS1HQ1HO2S1Ig00>0S1JQ!s9$Q!t~$>PS1KQ1=Q1AO2S1LO4Q1CQ1IO1O3S1M!t&%g00>mQ!s4%!s8$3S1Ng00@6!tM+g00AD!s4&!sI'Og00BM!u?+=Q1Bf5f4O6g00C`S1P!sA,f5!um$Dg!uV%f6g00F7S1Qg00FUS1RQ1BQ1Rg00G4S1SQ1Rf0g00GNS1TQ17!v4&2S1UO3i201npB012!sI$nQ!sV$!sg$UO3!s4$Hg00HYS1Vg00I6S1W!uu&Xg00ITS1YQ1UO1S1ZO3g00J4S1[!si$H!sr%O1Q1Y!so%O1!s?$Rg00J!s9&Q1Yf1!sI$f0O1!t@&Rf1f0!st$K6!s1$2O3i211y!tw$1i221x!s1$2S1\!tz$Xg00KY!sv$R!wx'@Q1Hf0!sN%!tQ$HQ1VQ1Wf0O2!sd']g00L>Q1AQ1Ag00LkS1^!sO$AO2O<S1_Q1UQ1ZQ!s<&ZO2S1`O<g00ME!vI'UQ1B!vI'!sR$XO3S1aQ!u}@\!t#'`!u6$]Q1AO1Q1_O<p,3LENO4S1bQ1ag00Ml!w#&cg00NQS1dQ1W!tZ&eg00NmQ!wZ+fg00OOg00OiS1gg00PDS1h!sF,i!tu'XQ1AO3O2Q1gQ1d!uw$WO2!sD-WO3O!}2$j!s5$Hg00P`g00QHS1k!~;$!~x&lQ1kQ!~<%!|h$nQ!t?&lO2S1oQ!t}&mO2!s?%g00QfQ1l!s9$S1pO2pB1000S1q!s/'r!s['!si$sg00RCS1tg00R_!s`%f1O3pB0000i232Ha!x>$3S1uQ1sQ1t!sf'pO2S1v!s}%pB1!sI$wf1Q1^g00SCS1xg00SiS1y!t='O2Q1oeS1zO1S1{Q1q!yd'>g00TJS1|g00U6g00Ub!v4%VK!s-%W4!s-&U!v9%2g00X3S1}!s=%X\g00Y;S1~O1O2O3Q!s?$Q1~O2!{P$YZO2Q1CQ1|!{m%0!s0$g00ZF!sg%ZdS20Q1Hf2O2f1g00[BS21!ye$!~m$[`S22!s5$g00\>S23g00\bS24!s;']MS25g00]lS26Q26g00^LS27g00^lS28Q!sQ&Q25Q!sG$Q!sB$_PS29!tR%`;S2:!u,$!xn&2S2;g00`^S2<Q!sA&4O2S2=!tb$aES2>O7g00aeS2?Q26O1Q!t79Q!t2$Q2=Q2<Q2;O4Q2>O7O8g00bG!sW,7O2S2@g00bif0f2!x8%c[S2Ag00d;S2B!{+%!s6%[f0f2O2Q2BO3dg00eG!tp$Wf1O3O4S2Ci244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!z,$7i284__x!#3S$8!y?'SQ1H!#4n$S2D!s5+2O3!zE-7!s+$8f0Q1Zf4f7O3i297__arith!t9$9i2:7__sat14!s7$:i2;!s7&3!s7$;!s='<3z12!s3$<i2=3H!s3&=i2>4cstr!s4$>i2?4LEN0!s4$?O4Q1TQ17f6!zf$ef!#9o06f5O6O6!zW$g@S2E!#9`&Q1~O3Q1QQ11Q1<O1S2Fg00hNS2Gp,2a1g00i[S2H!#>E'g00jCS2I!#35&2JO1S2KO1S2Lg00jhS2MQ2LQ1kQ!sK-Ng00kKS2OQ2LQ2NO2O3S2PO2S2QO2S2RQ2F!xS$Ff0g00l>S2SQ1<g00ldS2TQ1D!s[$S2UO2S2VO3i2@1b!wm$@Q1^Q2FQ2V!y>&FQ!sb$Q!s]$g00mB!s4$!t6$W!~n$2VO3e!sR'R!s5%g00mhS2Xg00nPS2Y!us'o<S2Z!uF$<Q2PO3S2[O3S2\g00ogS2]!sN$!uK$PO3O6!s|'\Q2VQ2FeO3g0116S2^Q18g012Hp,2rap,2spp,2gpp,2tpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1p,1Fp,2fcp,2a0!t_$p,2a2!xQ%p,1mOGS2_g013^!tL:t0p,2t1p,2t2!t[0!sv12a3p,2a4p,2a5p,2a6p,2a7!u'Y2t3p,2t4p,2t5p,2t6OOp,1!x,'!#:2%3Q2I!s%3!s>/!s/&KO1!s$%S2`O1S2a!s6'!s$02S2b!vH$Q2?Q2FO1S2!v>$g014eS2dQ18O1Q2M!{S$:O1S2e!{-&!tD/!s//!tS0!tq12IQ!|&%f!tf%gO1S2h!tb3S2i!s95jQ2OQ2eQ2j!|7%kg0163S2lQ2Y!tm&!tV&!|m&mO1S2n!tz$fO1S2o!sg$!s7%i!#:=%2M!s8'IQ2m!s^%p!sN-h!sN'PO4S2q!wG$5O1S2rg016_S2sg017fS2t!{H$!s+?g018S!w#&ug019@S2vQ2F!xT%2Q2uO4S2wQ!s;'a5!s;&!s8+t2O2S2x!s{'u!s?+s7!sf+y!sV-gpO2S2z!tY1!s\-3!t/3a1O2!sN43s11!sO&O4S2{O4S2|!sY+raO2S2}!uk7!t8,a7!t83s!t872s9!t7-~!un,0O2S30!u><!vG'S31!s;%!#5N$!sO4t4!sO+2O4O4O4Q2c!w{=!u6-6!u640!u688!u6+!tC,p!sP,!sV44!wH42!u/8!wp'!v8$33!sg,pO2S34!u4As2!t44!vo$5!sQ43s10!wH,36!tO,1O2S37!t0<!z~+38!t3,4!uA8!ws,9!uF':O4!#5:6!s%52IQ!#4s$S3;!s,%<O1S3=O1S3>!#30'3?O2S3@!#5&%cp,1mQ!#4u%O7Q1^g019bS3AQ11Q2eO1S3BO1S3CQ2vQ3BQ2kO2S3D!#<#$3Cg01:DS3EQ18Q2bO2Q3DO3dQ1^Q2Ag01;FS3FO2S3G!#Bn&1;fS3HQ2kO1Q3F!sR&3AQ1Gg01<fS3I!#T'$3JO1S3K!tD$JQ1JQ!s?$Q2qQ2rO4O2S3L!tR&Kg01=RS3M!s{&LO3dg01>CS3N!v}$Fg01?RS3Og01@ZS3PQ2s!wr1|Q!}Z,~Q!|Z+!|?'f!y#$QQ!{~%S3R!|%%3:O4S3S!wc$!vo;O2i2A1tpB012A!#=z$f0O5Q1QQ1Hg01AaS3!#@:$rO2S3U!s<%BAS3V!vq$_!tzS!y=%!u$%WO2S3XQ!~,/!yd+!u#<3i2B1z!u#$BQ2^!tT'!tQTQ3UO2S3YO2!vV+ZO4S3[!vY,\!tX>Q2MQ!#<94!#<,-!s8/!s22!sJ3!{u&]!{i'^!s,%_O1!s$AS3`!#<E%3`O2O3S3ag01CGS3bg01D3S3c!#;j%!#<,-!s~$!#<,,W!sA-]!sA,12!#<h$3d!~332I!#^t%!tV,eQ2OQ3dQ3e!tV%fO4S3gQ2rQ2sQ!vg&2A!{R%DeS3h!wH$Y!#3;&!xx$iO3S3j!#3N8!vq52`!tP1kO1S3l!s6,mO2S3n!#BX5!#3r-oO2S3pn010!s#$20000S3q!#4';Q!#3n'3aO2S3r!#3n&Q!#3i$3@O2Q3rO3dQ!#3Y&Q3HQ3a!#3T/!#3<3!vH$!#3<$s!#3<&Q3M!s^&s!#37$ERS3!{-%OQ!#3&$!vv%f0!~9;!#\x$S3u!wA%Q!w<'g01FaS3vO3g01GFS3w!s>$@Q2ZQ3d!s2$fO3O3Q!s?,!#KE$!~b$xO3!vO-101Q3qg01GkS3yQ3jQ3?Q3mQ3oQ2r!y$$f!#]/%3mO2!s1'oO2O9O4Q3jQ2A!#74$!~q%z!vS'jf0O3S3{!s3${Q!#3u-!ye/f1Q3nQ!x13!#3A<C4KsalpB112Cf1!t;+Q2BO3!#_#&!#\R,W!#f+$Q3iO2S3|O3S3}dS3~Q3}!#5y$Q3|!#SW%2Ag01I>S40!sZ'YO2S41!uN$4!#U5$!#4d$f1!#`o$!#Mp$AQ40Q41!{j%43!sN$g01I[S44Q1H!sA$H!sP+f0!sO&5!sw/0Q3Ug01J7S46!s1%KOS47!#7^$Q1bQ1aQ1cQ1eQ1fQ!#^k+1L_S48!#8+'49!#]%&DO2S4:!s4&!sB%;!s4&3UO2S4<!#U~'000S4=Q1nQ1rQ1uQ1wQ!#]%%!#[m$!#[k&Q!#[M%Q!#[F'1MPS4>!#Y]8!#Yt=g01N4S4?!wq'S4@g01NWS4AQ!s<%!u#%B!#Z<%!#Zi@4Bg01O>S4Cg01Oe!s9$!t%%lO2Q1<O3!#['&7Q2@Q2C!#Y{$!#Yo$!#Yf$Q1g!#b+%!tG%DQ1d!w=$pO2O2f!#Ws$9!#XW$!#Xc0D!#Xz%!so%DS4E!#Xp$!#Xi$!#Xa$!#XY%3O2S4F!yI/3U!uu&G!z{&!#Zx$g!yA,!z9&H!sF&SQ1Hf2f1O3S4I!x$'JQ!#[F$!sX%2f1O2S4K!sX$S4L!sL%Q4L!sd&3f2O3S4M!s>%g01P!#\4$2f1n20!}9'1!}:$000i2E1m!za$E!#l+$S4N!tv&4J!}:$E!s+$0S4Of!uH&!tn%P!}7&!u[%3S4Q!#>%+!#=,&n!#=,L!#R@:!#9I/mO1S4R!#9K-O1O1S4S!s95T!#<d%4TO!v/$UQ2lg01PhS4V!#<_5!si$!#Qf/4RO1S4!#<g&4W!sD+L!#<}&L!xL$O3S4XO4S4Y!#<9%!#@vI35!#@c&4Z!#D;,4[!#W49!#<#+O2S4\!#;FE4!~f$]O2S4^!#;I0nO2Q4]!#;I24U!#;I&S4_!#;L8!u[$O4O2S4`!#;L-!sa$4`!sa$aQ!#G[&!#;M,!#Fa$!u,;!#;N%AQ2XQ4Vp,2a0Q!#^>'4XO3O3S4b!s>$g01QTQ2FQ4b!vC'!#vI$!|w$cO2!sL'R2S4d!sq&L!sk$g01SA!#N[$1O6S4e!#Gk$2FQ!#bT$0!#`=$4fQ!#aM+!#`d,=!#aC$4gO2S4h!#8#%!#a>&4h!#a>5=Q!#a1%4h!#a1+4f!s5&2XQ!#a#$0Q2[O3S4iQ!#`g$0!#`g34iQ4h!#`g$!|s,!y@&!vr9!|sE!#[{2!s2+gO1S4j!|`5k!s95l!|s'l!{n%mQ!#[s'!#[;+!t#%!#[y$4nO1S4oO1S4!#[K,!t%$!}3,4!#Fl,!tW$!#[f'4q!|r7!s+5!#[&%!w\%!#TG$xQ!#ZX$zQ2{O4Q2}Q!},/!#R|92IQ3kO1S4r!uj,sO2S4t!}5GmO2S4u!#EU14\O2Q4u!}24m!#EU@4!#Qk'4v!}/0mO1Q4v!su$!}+4!vDD3Q!v<8S4w!v?8!um;!}u+!zf$!#QS+Q3!{k%rO2S4x!s7$!#QI:!tl8X!x&M!ti<3!#Q=?!yQ=!x{%4xO2S4y!y\JS4z!t[>!#QEA!}@+!#;D1!}a2!#;Y2!s;'4o!z]%{!}X1|!s3/}O1!s$AS4~!~0'~!~0$50Q3bg01TS!}R'!}m/}!#Q[;!tF$!sA&!#QS-!uU8!u1%!tZ451!#Qg%5!sq$S52O4S53!~`&!w1&!#Qg&UES54!#MT%4yQ3iO3O1S55!#lE8!~<,;!t;'!#S3,S57O2S58!sb6!~g-59O2S5:!#QO15;!~xF50O2S5<!~x3tO2Q5<!~x350!~xA!v0$!~x$5=!~x/!s^$5=!su$!{A$!~u+!vY%!#QJB!#QG%!vt0vO3O1!#Q%%4t!#QB+52!#QB,4tQ!#Q755;Q3yQ55Q4sQ57Q59!#Q2%5!#Q#&57!#Q2'59!#Q2%55!u{$!#Q$&55f0O3S5>!s3$>!#3T/!x~/f1Q58Q!wb3!#Q$<F4Kd!#Q$%F!#Q$'5!#N}$Q!#PX9Q54Q!#PV'4yO2S5?f0O2O1S5@!#PX=!s]%5?!#Dj$1S5A!t5%!#PX$5?!t/15O1S5B!#PV04xQ46!s+$7!#6\$!#PL:Q48!#6}'5C!#PG&=O2S5DQ!#P<'4x!$/`&!#K7%5EQ4Ei2G!#Lh%6pB212G!#Le?5F!uV24x!#Bo$5GO1S5!#LM$S5Ig01UcS5JQ5I!sU'G!{B$S5K!#L7%5KQ5I!#L''V>Q5GO1f0O4Q5KQ!#MW2H!sc$g01V_S5LQ4IO1!u;'MQ5LQ2DO!x='4K!t7&N!t7'NQ5LQ4M!sY'g01W8!#MA>!{}%!s+$2S5O!t[&5M!yN$1!s+$2S5P!wh%!#M<%5QQ5!#NX%!v2&3S5RO1g01WYp,1mfJQ1Wp!#{3/0!#{`4a4Q4yp!#{@-t3g01Y1S5SQ1E!v0$!$=/-JO4S5TQ1gQ!$&Q'JQ1@Q1WO!td$U!sX$F!s+$NQ1OO2S5VO2S5!wz$XO2fHQ5SQ5TQ5XfD!s1$UQ5WfCQ5SQ1FQ5VfG!s1$NQ1O!#7#$YLQ1M!{u%!{m$2!#k[&7O1!u_$1O1O2!$6&$!vb'YfE!#g}$O4O4S5Z!{/=9Q!#Wg6p-0!s%/!wX$!#Wy20Q1Hf1O2S5[!#W~&Q23!#Vm7!#X88g01ZWS5\!sB7f3O6!s]:Q!sX:4!sXT5!sXT6!sX=!#Y`@@Q4CQ2=O!#YF$S5]!t0;7O6O7!s$'S5^Q!$6S&!tE]4@!tE+_Q5]O7O8!#Zm:!yV$7i2H4__p!}H%Hi2I4__p!#:[$Ii2J4__p!#63$Ji2K4__p4!s4$Ki2L4__p5!s4$L!yZ7gf1Q1gf2Q1gf3Q1gf4!$@,&W!~}$5O2!s$'!s?+!#5F%`!sM&!z0$a!#6X,!$6k&H!s+$I!s+$!#YW$K!s+$Lf0Q1hQ1A!$>l$5b!so$L!s4&cQ5D!s7$KQ1DQ1AO2!s?&dQ4:Q1Ap,2ABO7!v=$!#]^5S5e!s/$DS5f!#7o:!#;%%1D!#9x&Fp,2a1Q3W!#9r&g01[;S5g!#GE+1D!#Sv$1g01[WS5h!s3$O1O4!tx'!v3$ig01\oS5jQ1DO1O6S5k!t<'A!t<02!t<-Q!t70A!t7%2Q!t2%2!$?S$1]PS5l!$Dd&S5mg01]mQ1A!t4%n!t4'=!t400!t4<=!#V=%!t4&0!u@$4cQ5jQ1=!sz%oO!zO%Fi2M1H!s1$M!s7%!s+4M!t1$F!#?6+3F!#?6>@!sF$!#>t9A!sc%!#>d5B!s]/0Q4xQ!#<|-!#;h$S5pQ5JQ5p!#<d+!#=$$!$Fi%Q5qQ5p!#;N'^N!#<d,qQ4NQ4OQ5QQ5Rg01_0!#:V`Q!#86=5CQ5EQ!zb&!#?Y;Q5kQ5nQ!wQ,!wLGn0112@01!#Ee$f0O1!sJ-@OBQ4gg01`HS5r!xZ&OBi2N3sf!#fp$NOB!s-$C!t;-C!s81012C!w#&3j!x[A42!x[>43!x[/!#ms/5!x[13UQ!#h@-!#B&$Q5OQ5PQ4PQ5LQ4QO1!#en4p!#{u[!#QA:!s;&;!#M5+sO1!s$AS5t!#P{%5t!#OG$uQ3bQ!#{V'1kQ2KO1!#Pc+!sy$!#P~81:!sA%S5v!#Q%+4{O1S5w!#PT&w!sG%xO4S5y!#{=5!#LV$!#45%iO3S5z!#{/856O1S5!#So'S5|O2S5}!#\-9=O1S5~!sS+60O2S61!#PE162!#PEFuO2S63!#zn2pO2Q63!#PE3u!#PEAy!#PE&64!#PE/uO1Q64!#PE%!#z60!v:&v!#ym+p!#Oj,x!#z--p!#Oj662Q3yQ5zQ3oQ5|Q60!#Oj&x!#O_&|!#Oj'60!#Oj&zQ!#Oj/zf0O3S65Q2AQ65!#yl>5}Q!w/3!#Oj<O2K!#==$O!#Oh+z!#Oh@40Q1!#{Z$66!#y2@!#:?&67!#OS%NQ4Of!s>&f1O3S68Q!#zn%!sQ$3S69!}m45}!}m84UQ!#n:'!#mT;!zm,O2S6:!z+:!#m>15}!#m>'4_Q!#lG>!sx;!#aP+!#l+$Q4eO5g01aVp,1mfG!#9;Hp!$I/3t3Q!#Lh8GO4S6;!#Lh/G!#Lh,6<Q5!wO$=O2fEQ5SQ6;Q6=fA!s1$<Q5Wf@!#LR+D!#LR+5YfB!#Kr+!#:_<!#BF$!#:S@!#9@%O!#9@,O!#9:,O!z=,!#9:?66!#9:=67!#8Z-68Q5LQ69!#8Z561!#mUU!#8W:!s8%!#wH$S6>O!#8@26?!s95@!#8S%6@O2O3S6AQ2lQ!#wJ'!{&%4nO1!#8X-!sn$!#8X+!$J/-!tD$!#wQ,kQ14!sa&!s4+!t7%BO4S6C!#mg/!$8h$!s2&3Q!$C>'36Q!$B:'!$Aw&!#t+,D!t#,S6DO2S6EO2Q!$Au'6FO4S6G!}P;!#8j'O2S6H!#8VE6AO2S6I!#8V161O2Q6I!#8V26A!#8V@!ux$!#8V$J!#8V-!s^$6J!#mo>!vLJ3Q!v%+!#ks%!u\;!#xU41!#xU+6BO3S6KO3Q6EQ!#x$$1Q2L!s>$!#wo&g01bnS6LQ3vQ2H!sD&2S6MO2Q!#wz3!wz-N!#wt&S6O!#xa%3i!sX+Q6Lf0Q!sk$!sP,!#y0&!xs+W!sH$O2Q6O!#xb%6NO2!sG,3|!sG&S6Pg01d;!sY+!#x4&6P!t-$!#xw&6LQ3i!tE,eQ3vg01eRO6!v>%Q3vQ6KO3S6QQ4d!ui$!v+&!sw+QQ6N!#y,2!zG&!wJ9!#y,G!$@J%6!$&g46S!~''S!|r%T!~'0!#mS-!sd$2O3Q5vQ!}A%U!#x&P!v|%!#tl66VQ2}Q3!#qO%!}4%Wp,!$L-:2IQ3<!u5%X!}A/Y!}AGTO2S6Z!}A3HO2Q6Z!}A4T!}ABU!}A+[!}A0TO1Q6[!#x2D!#w]$!uo/!xY%Y!|}B!y>$f0O5!y<-W!sa>!#?Y/!tO/!w@%4!tO3!#5K4!w01\!#?uH6Y!#?uC!t[5!$M@&!v+,\!#@9Pf]Q1Bp,1mfH!#@<4Q6E!#@?5!#e|0h5S6]Q1!$xa$@Q1@Q5mQ1A!#Ff%1R!#T1%1@O2!#?>;!$<j5!#cr4!#ch-!$<L@hRQ!$oJ$4@O3Q2<!#a&+!#_Y@!#?c%1HQ5l!$@5%f0O3!#]u$f0Q1A!#S]%!#\r5!#AO:O8!#CQ9HO4S6^!#CQ/H!#CQ-_!#CQ%`O2fFQ5SQ6^Q6`fB!s1$_Q5W!#C\$!#CQ$E!#CQ/C!#CQE!#hB3g01i5!$B$&!#lE+2r!#I#%a!#n&$1!#_&$Kg01iVQ2rg01j3!$B_'6bO2Q3UO!$q>'g01jP!s|+4DQ1gQ4<Q1hQ3!~m$2O2S6c!sR+k7!sR+1h!tJ&!#bc$!s4$3UO2Q1d!$>x&!#b^&g01k^!s_+6a!tv&6b!u1$!sJ+lD!sJ53UQ1D!sJ/jg01mF!uG,deQ6df4!{5$xQ!$z`$!u-%Q4DeO1Q6cf1Q1tQ1sf9f0f1O2i2P1!${q$PQ1sQ1v!yW$Pf:Q1zO1!#lGH!#l=Cg01nW!#h[T!$xG$!#h['O6!#iQ'!#mL9!#isD5_!#ivDA!}9,O7O8!#irB!s+$H!s+$I!s+$J!s+$K!s+$!#iJ7SQ1H!}i%3g01o;!#3|&!#i]2f5Q1gQ5af6!#i[05`!$G$$f2!ym,!#iSO5bQ!#i=$!#i&&fC!#i+$8!#384i2Q2z!$yw$Qi2R2H!$H0$R!tW'iO2ei2S2H!v9%Si2T2H!$z,$Ti2U2H!$yq$Ui2V2H!#4@$V!sh%!s+$!#N2$!#4F-D!s+$!#Nu>Q!#7j$!#Cy&O1S6eQ6eQ6DQ1KQ5i!#D}+!#8#%2F!w%&6e!#8#~!#8#0oXS6f!#8&&!#gL$!#Fd+g!#8:$!sG%!sM,@O3Q6g!$Lt'!#8PJ1Kf0!uk/K!s8&WO2!#M~-!#8j+D!#8jVOEOB!#S6%N!#S>B!#fa9!sJ%@!#f>H!sj:C!sj'Q2UQ5r!#o-%!tg'i2W2CP!s2$Wi2X3DST!s3$Xi2Y2W!t:%Yi2Z2MU!s2$Zi2[2M!}o%[i2\3SRC!s3$\i2]4DST!#{h$]i2^4junk!s4$^o").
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
        F (Z_to_bv 64 AddrU.f_memcpy) fc None m (seg_rom psegs)).
Proof.
  intros until junk. intros SRC LEN DST SEP MI.
  eapply memcpy_body; try eassumption.
  pose proof (rw_cells_bound _ _ _ _ DST) as B. cbn [cells_size csize Nat.add] in B.
  pose proof (bytes_at_bound _ _ _ _ SRC) as B2.
  pose proof (bv_unsigned_in_range 64 a2) as R. unfold bv_modulus in R. cbn in R. cbn. lia.
Qed.
