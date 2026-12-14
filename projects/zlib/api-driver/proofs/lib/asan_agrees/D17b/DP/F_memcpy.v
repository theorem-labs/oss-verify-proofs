(* RELOCATED Src_zlib_checksum_fuzzer_dsl -> Src_zlib_checksum_fuzzer_dsl (cross-target law dp7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]





















 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrP.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import STRW_tac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_F_memcpy () := KReplay.lz_vm "#$%LI47Corelib4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K!si+7Numbers7BinNums1N02!sD=8positive!sKI3C99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees3Lib4Step8rw_cellsC:!skT4D17b2DP5DPImg5psegsC!v5@;bv_unsignedK!w#A2I!uLY5Cells4cell00K!sje5C56Stdlib6ZArith6BinInt1Z6to_nat!u>B1!wdZ3Mem8bytes_at!sj^7mem_inv!siZ5Frame:munch_refl!{~=prod00I!{[=Z!{y/!sd81!w3<3add!u9`5!u9$!u|awmono!u|$!tYa!sn$!xB[ArrAu8arr_of_!}t+!ss]5!ss$!sgV6Common6StrFun8copied_0C!xQ15Logic8eq_ind_r!yU<3nat!yT/!sc-2eq0!s}3!s_,6lengthC4!yP&9micromega;ZifyClasses;rew_iff_rev!y{=max!#7[=Z!z^>6of_nat!tTB5mkrel!v@87iff_sym!t034Znat5Nat2Z7inj_iff!t3Eapp!sK68ZifyInst@!t{%_!#4o$_eqK!w=;1!t:B7!vu&!u+>9is_nonneg!v[<2le!sB<8max_spec!y19or!yK:3and00!tA>t!sB<>pow_po!u,'!y$@2!yc=pow!th84True!ti>:pow!tI&!|<<:comparison!sp>7!sL%eI!x35:ZM!x>,!s\$!~S$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!wS@3!t6K2K!#45?!sEB1!vBN!sR76VarMap1t!u#8!sD,2!sD@1I!sD?!x675Tauto8GFormula08I!vMC7!sQ'0C!su;5eKind!#>T<uni!t\?4kind!vD8!t|34K!t|L1!y]>5PExpr!zzF3Op2!z-/!uO8!sF=6option02!vX<8B!t~&C!ye@CZ!sT$Checker_sou!w5?bool!#BE>!sF$1!t@A=!t@0C!y}<4find!#>wcB!#@R&_CB_!#=b%!szc6!#?s$!#ALY8PropExec6v_andi!#LB@9bv_!#L@2!#Nk<1K!#PFC1!t>ADZ_to_bv_obligation_!sYB7!sY&!#8w;4land!sjBbv_wrapC4ELinuxProcessSemantics5Riscv3Sem5alu64K!sN@5Instr5aluop0:!szA7Prelude4sext!xAc8alu!xC%!soZStepFast;sf_evt_step!#SB]8F_memcpy;!s,%_post!#J|_3mkR!vDc7seg_rom!x3Hinstr08!tBZ6MState2MSK!xtItree02!sSO!#7KD1I!sHC0!zb;?!s<2>!tO$!sE+:fetch_word!#7;A2!t0Z8is_ecallI!wsM0!}$BDecodeC:d!s-$_any!|=c8sf_congTK!u\Y>machine_result01I!snY=!sn'stat!#HT>6modul!#TTZ4Exec3evt!|PN5!sRG;branch_cond01!#67H6bv_eqb!x1k1!#8QD2w0!#9D@6bv_!#Zp\!ta+<sf_!v/&pc!#NH<eqb!#Sz76!#W<$!tTZ7ZBridgeBinr64!#c^'_lit!sxb:zr_mod!}-$!#B\49SatDivModCZ!sM$!#P:$!#Qd'!#GpC5!#GED1!#GEH5!sMI3!t?E7!}?=eqb_eq!#?6M1!#\q;trans!#?%hd!#?%[!#;8%=!#CN&plus0!~ZT2!#^O;4neg!{V95proj!#Is+4Bool!s'$=negb_true!#\N$!sb63no!#Y$<7eqb_neqC;!#A?d!s^&6mc_71c!#]073and!#jw[!#A\$7outside!|=F3!#3B;sym!xraC!xr'!#o~,!w'=add_0_r!#5><sub!sd=sub!sd$!xl5>!xl$fals!xm%!x3rec!vCV!#O61land_3!yut4!~jc6v!~h_4StepD!#9/'!x{'!#;_\!ym&6w0_lit!vMr6e4C3!#=k$7tactics<f_equal_help!#83D4!z\=div_mo!{c=3mul!sC=di!#R:<=mod_pos_bound!sMAneg!sM25!u>$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#4q7!#g'$!#4rZ9LiaTuning9zify_don!#4xF7!#h^75False!#`27!x-23".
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
    evt psegs POST (ST (addr! (AddrP.f_memcpy + 0x3c0)) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evt psegs POST (ST (addr! (AddrP.f_memcpy + 0x394)) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evt psegs POST (ST (addr! (AddrP.f_memcpy + 0x38c)) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evt psegs POST (ST (addr! (AddrP.f_memcpy + 0x340)) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evt psegs POST (ST (addr! (AddrP.f_memcpy + 0x68)) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evt psegs POST (ST (addr! (AddrP.f_memcpy + 0x338)) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evt psegs POST (ST (addr! (AddrP.f_memcpy + 0x60)) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evt psegs POST (ST (addr! (AddrP.f_memcpy + 0x2ac)) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evt psegs POST (ST (addr! (AddrP.f_memcpy + 0x17c)) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evt psegs POST (ST (addr! (AddrP.f_memcpy + 0x15c)) m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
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
    evt psegs POST (ST (addr! (AddrP.f_memcpy + 0x12c)) m1 x5 x6 x7 xa1 xa2 xa3 (Z_to_bv 64 15) x15 x16 x17 x28).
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
    evt psegs POST (ST (addr! (AddrP.f_memcpy + 0x120)) m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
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
    evt psegs POST (ST (addr! (AddrP.f_memcpy + 0xa4)) m1 x5 x6 x7 xa1 xa2 xa3 (LW w) (Z_to_bv 64 17) x16 x17 x28).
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
    evt psegs POST (ST (addr! (AddrP.f_memcpy + 0x88)) m1 x5 x6 x7 xa1 xa2 xa3 (LW w) x15 x16 x17 x28).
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
    evt psegs POST (ST (addr! (AddrP.f_memcpy + 0x1ac)) m1 x5 x6 x7 xa1 xa2 xa3 (LW w) (Z_to_bv 64 18) x16 x17 x28).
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
    evt psegs POST (ST (addr! (AddrP.f_memcpy + 0x198)) m1 x5 x6 x7 xa1 xa2 xa3 (LW w) x15 x16 x17 x28).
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
    evt psegs POST (ST (addr! (AddrP.f_memcpy + 0x240)) m1 x5 x6 x7 xa1 xa2 xa3 (LW w) (Z_to_bv 64 16) x16 x17 x28).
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
    evt psegs POST (ST (addr! (AddrP.f_memcpy + 0x21c)) m1 x5 x6 x7 xa1 xa2 xa3 (LW w) x15 x16 x17 x28).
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
    evt psegs POST (ST (addr! (AddrP.f_memcpy + 0x74)) m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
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
    evt psegs POST (ST (addr! (AddrP.f_memcpy + 0x50)) m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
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
    evt psegs POST (ST (addr! (AddrP.f_memcpy + 0x48)) m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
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
    evt psegs POST (ST (addr! (AddrP.f_memcpy + 0x18)) m1 x5 x6 x7 xa1 xa2 xa3 xa4 (Z_to_bv 64 1) x16 x17 x28).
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
    evt psegs POST (ST AddrP.f_memcpy m t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3).
  Proof using AB LEN SEP.
    ltac2:(KReplay.run1z (kr_t_F_memcpy ()) [] "#%AAp%1p%2p%3p%4p%5p%6p'2g0000S10g000PS11g0013S12g001QS13Q!s%$g0026S14O1O1S15O1S16!s2%7O1g002[g003`S18p,1mg004gS19Q12Q!sh'Q!sW':O1S1;O1S1<p,2a0O2S1=g005QS1>g0061S1?g0075g0089S1@Q19Q!sS%2O2S1AO1S1Bf0O2g008YS1CQ1?O1O3O4g0099Q!tS%!s\,1O2S1Dp,3srcO4S1Eg00:=!sM&O2S1Fg00;@Q!tM$<HS1Gg00<hS1HQ1HO2S1Ig00=FS1JQ!s9$Q!t~$=fS1KQ1=Q1AO2S1LO4Q1CQ1IO1O3S1M!t&%g00>CQ!s4%!s8$3S1Ng00?F!tM+g00@N!s4&!sI'Og00AQ!u?+=Q1Bf5f4O6g00B^S1P!sA,f5!um$C_!uV%f6g00DiS1Qg00EGS1RQ1BQ1Rg00EfS1SQ1Rf0g00F@S1TQ17!v4&2S1UO3i201npB012!sI$`Q!sV$!sg$UO3!s4$Hg00GKS1Vg00GhS1W!uu&Xg00HFS1YQ1UO1S1ZO3g00HfS1[!si$H!sr%O1Q1Y!so%O1!s?$Rg00IK!s9%Q1Yf1!sI$f0O1!t@&Rf1f0!st$Ih!s1$2O3i211y!tw$1i221x!s1$2S1\!tz$Xg00JK!sv$R!wx'@Q1Hf0!sN%!tQ$HQ1VQ1Wf0O2!sd']g00K0Q1AQ1Ag00K]S1^!sO$AO2O<S1_Q1UQ1ZQ!s<&ZO2S1`O<g00L7!vI'UQ1B!vI'!sR$XO3S1aQ!u}@\!t#'`!u6$]Q1AO1Q1_O<p,3LENO4S1bQ1ag00L^!w#&cg00MCS1dQ1W!tZ&eg00M_Q!wZ+fg00NAg00N[S1gg00O6S1h!sF,i!tu'XQ1AO3O2Q1gQ1d!uw$WO2!sD-WO3O!}2$j!s5$Hg00ORg00P:S1k!~;$!~x&lQ1kQ!~<%!|h$nQ!t?&lO2S1oQ!t}&mO2!s?%g00PXQ1l!s9$S1pO2pB1000S1q!s/'r!s['!si$sg00Q5S1tg00QQ!s`%f1O3pB0000i232Ha!x>$3S1uQ1sQ1t!sf'pO2S1v!s}%pB1!sI$wf1Q1^g00R5S1xg00R[S1y!t='O2Q1oeS1zO1S1{Q1q!yd'>g00S<S1|g00Shg00TT!v4%U=!s-&f!s-%VG!v9%2g00VeS1}!s=%WNg00WmS1~O1O2O3Q!s?$Q1~O2!{P$XLO2Q1CQ1|!{m%0!s0$g00Y8!sg%YVS20Q1Hf2O2f1g00Z4S21!ye$!~m$ZRS22!s5$g00[0S23g00[TS24!s;'\?S25g00\^S26Q26g00]>S27g00]^S28Q!sQ&Q25Q!sG$Q!sB$^BS29!tR%^mS2:!u,$!xn&2S2;g00_PS2<Q!sA&4O2S2=!tb$`7S2>O7g00`WS2?Q26O1Q!t79Q!t2$Q2=Q2<Q2;O4Q2>O7O8g00a9!sW,7O2S2@g00a[f0f2!x8%bMS2Ag00bmS2B!{+%!s6$cMf0f2O2Q2BO3dg00d!t2$1Wf1O3O4S2Ci244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!z,$7i284__x!#3S$8!y?'SQ1H!#4n$S2D!s5+2O3!zE-7!s+$8f0Q1Zf4f7O3i297__arith!t9$9i2:7__sat14!s7$:i2;!s7&3!s7$;!s='<3z12!s3$<i2=3H!s3&=i2>4cstr!s4$>i2?4LEN0!s4$?O4Q1TQ17f6!zf$dX!#9o06f5O6O6!zW$elS2E!#9`&Q1~O3Q1QQ11Q1<O1S2Fg00g4S2Gp,2a1g00h;S2H!#>E'g00hcS2I!#35&2JO1S2KO1S2Lg00iHS2MQ2LQ1kQ!sK-Ng00ikS2OQ2LQ2NO2O3S2PO2S2QO2S2RQ2F!xS$Ff0g00j^S2SQ1<g00kDS2TQ1D!s[$S2UO2S2VO3i2@1b!wm$@Q1^Q2FQ2V!y>&FQ!sb$Q!s]$g00kb!s4$!t6$W!~n$2VO3e!sR'R!s5%g00lHS2Xg00m0S2Y!us'm\S2Z!uF$<Q2PO3S2[O3S2\g00nGS2]!sN$!uK$PO3O6!s|'\Q2VQ2Fe!w7$oPS2^Q18g010\p,2rap,2spp,2gpp,2tpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1p,1Fp,2fcp,2a0!t_$p,2a2!xQ%p,1mOGS2_g011l!tL:t0p,2t1p,2t2!t[0!sv12a3p,2a4p,2a5p,2a6p,2a7!u'Y2t3p,2t4p,2t5p,2t6OOp,1!x,'!#:2%!s%$2I!yb$!s2'!s/213Q2KO1!s$'S2`!s,%aO1S2b!s;'c!sH+2S2d!vN$Q2?Q2FO1S2e!#Fp$12mS2fQ18O1Q2M!{Y$:O1S2g!{4&!tS;!sA+!s/%!s%+!s8&!|0$h!tU%iO1S2j!t|,!tm'k!s95lQ2OQ2gQ2l!|=%mg0145S2nQ2Y!tm&!tV&!|s&oO1S2p!tz$hO1S2q!sg$!s7%k!#:C%2M!s8'IQ2o!s^%r!sN-j!sN'PO4S2s!wM$5O1S2tg014aS2ug015bS2v!{N$!s+?g016O!w#&wg017<S2xQ2F!xZ%2Q2wO4S2yQ!s;'a5!s;&!s8+t2O2S2z!s{'w!s?+s7!sf+{!sV-gpO2S2|!tY1!s\-3!t/3a1O2!sN43s11!sO&O4S2}O4S2~!sY+raO2S30!uk7!t8,a7!t83s!t872s9!t7,31!un,0O2S32!u><!vG'S33!s;%!#5T$!sO4t4!sO+4O!s$$Q2e!w{=!u6-6!u640!u688!u6+!tC,pO!u0=4!wH42!u/8!wp'!v8%5!sg,pO2S36!u4As2!t44!vo$7!sQ43s10!wH-8!tO,1O2S39!t0<!z~+3:!t3,4!uA8!ws,;!uF'<O4!#5@62IQ!#4U+S3=O2S3>!#4X%ep,1mQ!#4K%O7Q1^g017^S3?Q11Q2gO1S3@O1S3AQ2xQ3@Q2mO2S3!#As%3Ag018@S3CQ18Q2dO2Q3BO3dQ1^Q2Ag019BS3DO2S3E!#BJ&19bS3FQ2mO1Q3D!sR&3?Q1Gg01:bS3G!#S_$3HO1S3I!tD$HQ1JQ!s?$Q2sQ2tO4O2S3J!tR&Ig01;NS3K!s{&JO3dg01<?S3L!vS$Fg01=HS3Mg01>PS3NQ2u!wH1~Q!}0+31Q!|0+!{m'f!xU$OQ!{T%S3P!{W%3<O4S3Q!w9$!vo;O2i2A1tpB012A!#=V$f0O5Q1QQ1Hg01?WS3RQ1DQ2tO2S3!#SL$1@7S3T!vq$_!tzS!xk%!u$%UO2S3VQ!}[/!y:+!u#<3i2B1z!u#$BQ2^!tT'!tQTQ3SO2S3WO2!vV+XO4S3Y!vY,Z!tX>Q2MQ!#;g4!#=K1!#=H5I!sJ7;!{`%[!{i'\!s,%]!#;c2!s$3S3^!#;s%3^O2O3S3_g01A7S3`g01AcS3a!#;@%!#;[-!s~$!#;[,W!sA-[!sA,12!#<>$3b!#?{/!u;&6!tV1cQ2OQ3bQ3c!tV%dO4S3eQ2tQ2uQ!vg&2A!{R%BUS3f!wH$W!~i'WO2S3gO3S3h!~|7I!vY3!#@z$!tI%i!tX1jO2S3k!#B+5!su,bO1S3lO1S3mO1S3n!sc,oO2S3pn010!s#$20000S3q!#4;;Q!#3~'3_O2S3r!#3~&Q!#3y$3>O2Q3rO3dQ!#3i&Q3FQ3_!#3d/!#3L3!vX$!#3L$s!#3L&Q3K!s^&s!#3G$CBS3t!{>$MQ!#3:$!w-%f0!~I;!#\d$S3u!wQ%Q!wL'g01DKS3vO3g01E0S3w!s>$>Q2ZQ3b!s2$dO3O3Q!s?,!#K1$!~r$xO3!vO-101Q3qg01EUS3yQ3hQ3=Q3jQ3oQ2t!y8$d!#\s%3jO2!s1'oO2O9O4Q3hQ2A!#7D$!#3%$z!vS'hf0O3S3{!s3${Q!#4,-!yu/f1Q3kQ!x13!#3Q<C4KsalpB112Cf1!t;+Q2BO3!#^k&!#\>,W!#ep$Q3gO2S3|O3S3}dS3~Q3}!#61$Q3|!#SC%2Ag01FbS40!sZ'WO2S41!uN$4!#Ty$!#4t$f1!#`[$!#M\$AQ40Q41!{z%43!sN$g01G?S44Q1H!sA$H!sP+f0!sO&5!sw/0Q3Sg01G[S46!s1%HmS47!#7n$Q1bQ1aQ1cQ1eQ1fQ!#^W+1J7S48!#8<'49!#\m&DO2S4:!s4&!sB%;!s4&3SO2S4<!#Uj'000S4=Q1nQ1rQ1uQ1wQ!#\m%!#[Y$!#[W&Q!#[9%Q!#[2'1JhS4>!#YI8!#Y`=g01KLS4?!wq'S4@g01KoS4AQ!s<%!u#%B!#Z$%!#ZU@4Bg01LVS4Cg01M=!s9$!t%%lO2Q1<O3!#Zo&7Q2@Q2C!#Yg$!#Y[$!#YR$Q1g!#ap%!tG%DQ1d!w=$pO2O2f!#W_$9!#XC$!#XO0D!#Xf%!so%DS4E!#X\$!#XU$!#XM$!#XE%3O2S4F!yI/3S!uu&G!z{&!#Zd$g!yA,!z9&H!sF&SQ1Hf2f1O3S4I!x$'JQ!#[2$!sX%2f1O2S4K!sX$S4L!sL%Q4L!sd&3f2O3S4M!s>%g01M`!t4%f1n20!}9'1!}:$000i2E1m!za$E!#kp$S4N!tv&4J!}:$E!s+$0S4Of!uH&!tn%P!}7&!u[%3S4Q!#>9+!#==&k!#==L!#Q~:!#8w/oO1S4R!#9S-O1O1S4S!s95T!#<t%4TO!v/$UQ2ng01N@S4V!#<o5!si$!#QL/4RO1S4!#<w&4W!sD+L!#=5&L!xL$O3S4XO4S4Y!#<I%!#A-I37!#@s&4Z!#DK,4[!#Vx9!v3%3iO1S4\O1S4!#?q+2S4^!#;VE4UO2S4_O2S4`!#;Y0kO2Q4_!#;Y24U!#;Y&S4a!#;\8!uk$O4O2S4b!#;\-!sa$4b!sa$cQ!#G{&!#;],!#G%$!u,;!#;^%AQ2XQ4Vp,2a0Q!#^:'4XO3O3S4d!s>$g01NlQ2FQ4d!vS'!#vE$!}/$eO2!sL'OJS4f!sq&L!sk$g01PS!#NQ$1O6S4g!#H3$2FQ!#bP$0!#`9$4hQ!#aI+!#``,=!#a?$4iO2S4j!#87%!#a:&4j!#a:5=Q!#a,%4j!#a,+4h!s5&2XQ!#`{$0Q2[O3S4kQ!#`c$0!#`c34kQ4j!#`c$!}',!yP&!vr9!}'E!#[q2!s2+!z0$l!|p5m!s95n!}''n!{~%oQ!#[i'!#[1+!t#%!#[o$4pO1S4qO1S4!#[A,!t%$!}C,4!#G4,!tW$!#[\'4s!}&7!s+5!#Zx%!w\%!#T=$zQ!#ZN$|Q2}O4Q30Q!}=/!#Rr9!}&,S4tO2S4u!},GoO2S4v!#E]14^O2Q4v!}&4o!#E]@4!#R''4w!}#0oO1Q4w!su$!||4!v<D3O!v48S4x!v78!um;!}m+!z^$!#Qk+Q3R!{c$!vQ$y!s7$!#Qa:!tl8V!wzM!ti<3!#QU?!yI=!xs%4yO2S4z!yTJS4{!t[>!#Q]A!#Mp4!}Y8!#;a2!s;'4q!z]%|!}P1}!s3/~O1!s$AS50!~$&50!~$$51Q3`g01Q_!}J'!}e/~!#Qs;!tF$!sA&!#Qk-!uU8!u1%!tZ52!#R#%52!tZ%3O4S54!~X&!w1&!#R#&RQS55!#M\%4zQ3gO3O1S56!#l98!vu,aO1S57!t>%8!tK/9O2S5:!se94\!sP/;O2S5<!#Q_15=!#3$E51O2S5>!#3$2uO2Q5>!#3$251!#3$@!v8$O4O2S5?!#3$-!s^$5?!su$!#QZ0!va%!#QZB!#QW%!v|0vO3O1!#Q9%4u!#QR+53!#QR,4uQ!#QG55=Q3yQ56Q4tQ59Q5;!#QB%5!#OJ&59!#QB'5;!#QB%56!u{$!#Q8&56f0O3S5@!s3$@!#3\/!y-/f1Q5:Q!wb3!#Q8<F4Kd!#Q8%F!#Q8'56!#Hs$!#Ph9Q55Q!#Pf'4zO2S5Af0O2O1S5B!#Ph=!s]%5!$/J$O1S5C!t5%!#Ph$5A!t/15O1S5D!#Pf04yQ46!s+$7!#6d$!#P\:Q48!#7,'5E!#PW&=O2S5FQ!#PL'4y!$/\&!#KG%5GQ4Ei2G!#Lx%6pB212G!#Lu?5H!uV24y!#Bo$5IO1S5J!#L'$5Kg01RoS5LQ5K!sU'I!{B$S5!#L/%Q5MQ5K!#L;'SJQ5IO1f0O4Q5MQ!#Mg2H!sc$g01SkS5NQ4IO1!u;'OQ5NQ2DO!x='4K!t7&P!t7'PQ5NQ4M!sY'g01TD!#MQ>!{}%!s+$2S5Q!t[&5O!yN$1!s+$2S5R!wh%!#ML%5SQ5NQ!#MO$!v2%3S5TO1g01T!zG$fJQ1Wp!#{//0!#{\4a4Q4zp!#{<-t3g01V7S5UQ1E!v0$!$='-JO4S5VQ1gQ!$&M'JQ1@Q1WO!td$W!sX$F!s+$NQ1OO2S5XO2S5YO2S5ZO2fHQ5UQ5VQ5ZfD!s1$WQ5YfCQ5UQ1FQ5XfG!s1$NQ1O!#7/$VRQ1M!{u%!{m$2!#k{&7O1!u_$1O1O2!$5~$!vb'[fE!#hE$O4O4S5\!{/=9Q!#Ww6p-0!s%/!wX$!#X120Q1Hf1O2S5]!#X6&Q23!#V}7!#XH8g01WWS5^!sB7f3O6!s]:Q!sX:4!sXT5!sXT6!sX=!#Yp@@Q4CQ2=!#YV%S5_!t0;7O6O7!s$'S5`Q!$6O&!tE]4@!tE+aQ5_O7O8!#Z}:!yV$7i2H4__p!}H%Hi2I4__p!#:[$Ii2J4__p!#63$Ji2K4__p4!s4$Ki2L4__p5!s4$L!yZ7gf1Q1gf2Q1gf3Q1gf4!$@%&W!~}$5O2!s$'!s?+!#5F%b!sM&!z0$c!#6X,!$6g&H!s+$I!s+$!#Yg$K!s+$Lf0Q1hQ1A!$>h$5d!so$L!s4&eQ5F!s7$KQ1DQ1AO2!s?&fQ4:Q1Ap,2ABO7!v=$!#]n5S5g!s/$DS5h!#7o:!#;%%1D!#9x&Fp,2a1Q3U!#9r&g01X;S5i!#GM+1D!#Sv$1g01XWS5j!s3$O1O4!tx'!v3$kg01YiS5lQ1DO1O6S5m!t<'A!t<02!t<-Q!t70A!t7%2Q!t2%2!$?O$1ZJS5n!$D`&S5og01ZgQ1A!t4%p!t4'=!t400!t4<=!#V=%!t4&0!u@$4eQ5lQ1=!sz%qO!zO%Fi2M1H!s1$M!s7%!s+4M!t1$F!#?6+3D!#?6>B!sF$!#>t9C!sc%!#>d5D!s]/0Q4yQ!#<|-J!#;<%rQ5LQ5r!#<d+!#=$$s!#;S&sQ5r!#;N'[H!#<d,sQ4NQ4OQ5SQ5Tg01[j!#:V`Q!#86=5EQ5GQ!zb&!#?Y;Q5mQ5pQ!wQ,!wLGn0112@01!#Ee$f0O1!sJ-@OBQ4ig01]<S5t!xZ&OBi2N3sf!#g$$NOB!s-$C!t;-C!s81012C!w#&3h!x[A42!x[>43!x[/!#n'/5!x[13SQ!#hP-G!s^%5QQ5RQ4!#@n$QO1!#e~4p!#|=[!#QI:!s;&;!#M5+uO1!s$AS5v!#Q'&v!#OO$wQ3`Q!#{v'1kQ2KO1!#Pk+!sy$!#Q-81:!sA%S5x!#Q1+4|O1S5y!#P\&y!sG%zO4S5{!#{]5!#LV$!#45%gO3S5|!#{O8!ut%!#PL$!uE/}O2S5~!sZ6!#z},60O2S61!#PD162!#PDFwO2S63!#z}2pO2Q63!#PD3w!#PDA{!#PD&64!#PD/wO1Q64!#PD%!#zE0!v9&v!#y|+p!#Oi,z!#z=-p!#Oi662Q3yQ5|Q3oQ5}Q60!#Oi&z!#O^&}!#Oi'60!#Oi&|Q!#Oi/|f0O3S65Q2AQ65!#y{>5~Q!w/3!#Oi<O2K!#=<$O!#Og+|!#Og@40Q1!#{i$66!#yA@!#:>&67!#OR%NQ4Of!s>&f1O3S68Q!#z}%!sQ$3S69!}l45~!}l84UQ!#nI'!#mc>!#X5-O2S6:!z1:!#mB15~!#mB'4aQ!#lK>!sx;!#a\+!#l0$Q4gO5g01^Dp,1mfG!#9?Hp!$I/3t3Q!#Ll8GO4S6;!#Ll/G!#Ll,6<Q5YO2S6=O2fEQ5UQ6;Q6=fA!s1$<Q5Yf@!#LV+D!#LV+5[fB!#Kv+!#:c<!#BJ$!#:W@!#9D%O!#9D,O!#9>,O!zB,!#9>?66!#9>=67!#8^-68Q5NQ69!#8^561!#mYU!#8[:!s8%!#w\$S6>!#5{0O1S6?!s95@!#8W%6@O2O3S6AQ2nQ!#w^'!{/%4pO1!#8\-!sn$!#8\+!$J%-!tD$!#we,kQ14!sa&!s4+!t7%BO4S6C!#mk/!$94$!s2&5Q!$C8'38Q!$B4'!$Aq&!#t0,D!t#,S6DO2S6EO2Q!$Ao'6FO4S6G!}U:2IQ3mO1S6HO!}X-I!#8cE6AO2S6J!#8c161O2Q6J!#8c26A!#8c@!v$$!#8c$K!#8c-!s^$6K!#n'>!vTJ3O!v1+!#l/%!u\;!#xa41!#xa+6BO3S6LO3Q6EQ!#x4$1Q2L!s>$!#w{&g01_VS6MQ3vQ2H!sD&2S6NO2Q!#x-3!x&-O!#x$&S6P!#xm%3g!sX+Q6Mf0Q!sk$!sP,!#y<&!x{+W!sH$O2Q6P!#xn%6OO2!sG,3|!sG&S6Qg01`]!sY+!#x@&6Q!t-$!#y'&6MQ3g!tE,eQ3vg01anO6!v>%Q3vQ6LO3S6RQ4f!ui$!v+&!sw+RQ6O!#y92!zO&!wJ9!#y9G!$@v%6!$&p46!$&p&6!$&p$6U!~30!#mg-6!$&k&5xQ!}I%V!#x6P!v|%!#u$66WQ30Q3X!#qc$!}<%Xp!#x<8!}41Y!}4GUO2S6Z!}43IO2Q6Z!}44U!}4BV!}4+[!}40UO1Q6[!#x9D!#wd$!ub/!xL%Y!|pB!y1$f0O5!y/-X!sa>!#?Y/!tO/!w3%!#up&!tO+!#?u72IQ3!$#K02S6\!#?zH6Y!#?zC!te5!$Mi&!v6,\!#@>Pc3Q1Bp,1mfH!#@A4Q6E!#@D5!#f,0dES6]Q1!$xf$@Q1@Q5oQ1A!#Fp%1R!#T:%1@O2!#?C;!$='5!#c{4!#cq-!$<e@dbQ!$oO$4@O3Q2<!#a3+!#_b@!#?h%1HQ5n!$@N%f0O3!#]~$f0Q1A!#Sf%!#\{5!#AT:O8!#CV9HO4S6^!#CV/H!#CV-_!#CV%`O2fFQ5UQ6^Q6`fB!s1$_Q5Y!#Ca$!#CV$E!#CV/C!#CVE!#hK3g01eE!$BA&!#lN+2t!#I1%a!#n3$1!#_3$Kg01efQ2tg01fC!$Bx'6bO2Q3SO!$qC'g01f`!s|+4DQ1gQ4<Q1hQ3S!s:$O2S6c!sR+gG!sR+1h!tJ&!#bl$!s4$3SO2Q1d!$?9&!#bg&g01gn!s_+6a!tv&6b!u1$!sJ+hT!sJ53SQ1D!sJ-i:g01iV!uG,deQ6df4!{5$xQ!$ze$!u-%Q4DeO1Q6cf1Q1tQ1sf9f0f1O2i2P1!${v$PQ1sQ1v!yW$Pf:Q1zO1!#lPH!#lFCg01ja!#hdT!$xL$!#hd'O6!#iZ'!#mU9!#i|D5a!#j#DA!}9,O7O8!#i{B!s+$H!s+$I!s+$J!s+$K!s+$!#iS7SQ1H!}i%3g01kE!#3|&!#if2f5Q1gQ5cf6!#id05b!$GA$f2!ym,!#i\O5dQ!#iF$!#i3&fC!#i5$8!#384i2Q2z!#aE$Qi2R2H!$HI$R!tW'iO2ei2S2H!v9%Si2T2H!$z2$Ti2U2H!$yv$Ui2V2H!#4@$V!sh%!s+$!#N7$!#4F-D!s+$!#Nz>Q!#7j$!#Cv&O1S6eQ6eQ6DQ1KQ5k!#Dz+!#8#%2F!w%&6e!#8#~!#8#0kbS6f!#8&&!$Ll$!#Fa+g!#8:$!sG%!sM,@O3Q6g!$M5'!#8PJ1Kf0!uk/K!s8&WO2!#N'-!#8j+D!#8jVOEOB!#S;%N!#SCB!#fj9!sJ%@!#fGH!sj:C!sj'Q2UQ5t!#o7%!tg'i2W2CP!s2$Wi2X3DST!s3$Xi2Y2W!t:%Yi2Z2MU!s2$Zi2[2M!}o%[i2\3SRC!s3$\i2]4DST!#{q$]i2^4junk!s4$^o").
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
        F (Z_to_bv 64 AddrP.f_memcpy) fc None m (seg_rom psegs)).
Proof.
  intros until junk. intros SRC LEN DST SEP MI.
  eapply memcpy_body; try eassumption.
  pose proof (rw_cells_bound _ _ _ _ DST) as B. cbn [cells_size csize Nat.add] in B.
  pose proof (bytes_at_bound _ _ _ _ SRC) as B2.
  pose proof (bv_unsigned_in_range 64 a2) as R. unfold bv_modulus in R. cbn in R. cbn. lia.
Qed.
