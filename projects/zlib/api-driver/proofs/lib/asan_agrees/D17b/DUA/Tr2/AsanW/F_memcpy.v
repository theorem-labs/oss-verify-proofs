(*                     (                           ;              v3, for A_A00 via D6A.AMemcpyW): r2 ASan twin (pin         ) of
   the 11-15 D17b/AsanW/F_memcpy (musl memcpy), module OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_memcpy. Text = tree
   a1's (replay count 0) through                                +              (24 LIT, all mapped to memcpy+<off>), no hand
   edit. Symbol + offset only. *)
(* reloc14 d411dacbd8c5423ca3791c14cf5a3932 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (dslasan) *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import StrwF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_F_memcpy () := KReplay.lz_vm "#$&_I47Corelib4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K!si+7Numbers7BinNums1N02!sD=8positive!sKI3C99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees3Lib4Step8rw_cellsC<!skT4D17b3DUA3Tr25AsanW4AImg5asegsC!v?@;bv_unsignedK!w1A2I!uVY5Cells4cell00K!sje5C56Stdlib6ZArith6BinInt1Z6to_nat!u>B1!wnZ3Mem8bytes_at!sj^7mem_inv!siZ5Frame:munch_refl!|0=prod00I!{e=Z!|'/!sd81!w3<3add!u9`5!u9$!u|awmono!u|$!tYa!sn$!xB[ArrAu8arr_of_!}~+!ss]5!ss$!sgV6Common6StrFun8copied_0C!xQ15Logic8eq_ind_r!yU<3nat!yT/!sc-2eq0!s}3!s_,6lengthC4!yP&9micromega;ZifyClasses;rew_iff_rev!y{=max!#7e=Z!z^>6of_nat!tTB5mkrel!v@87iff_sym!t034Znat5Nat2Z7inj_iff!t3Eapp!sK68ZifyInst@!t{%_!#4o$_eqK!w=;1!t:B7!vu&!u+>9is_nonneg!v[<2le!sB<8max_spec!y19or!yK:3and00!tA>t!sB<>pow_po!u,'!y$@2!yc=pow!th84True!ti>:pow!tI&!|<<:comparison!sp>7!sL%eI!x35:ZM!x>,!s\$!~S$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!wS@3!t6K2K!#45?!sEB1!vBN!sR76VarMap1t!u#8!sD,2!sD@1I!sD?!x675Tauto8GFormula08I!vMC7!sQ'0C!su;5eKind!#>T<uni!t\?4kind!vD8!t|34K!t|L1!y]>5PExpr!zzF3Op2!z-/!uO8!sF=6option02!vX<8B!t~&C!ye@CZ!sT$Checker_sou!w5?bool!#BE>!sF$1!t@A=!t@0C!y}<4find!#>wcB!#@R&_CB_!#=b%!szc6!#?s$!#ALY8PropExec6v_andi!#LB@9bv_!#L@2!#Nu<1K!#PPC1!t>ADZ_to_bv_obligation_!sYB7!sY&!#8w;4land!sjBbv_wrapC4ELinuxProcessSemantics5Riscv3Sem5alu64K!sN@5Instr5aluop0:!szA7Prelude4sext!xAc8alu!xC%!soU4LibA5StepF<sf_evtF_stepC=!sqU!#SK48F_memcpy7CANSEC1;!s5%_post!#K6_3mkR!vVc7seg_rom!xEHinstr08!tBZ6MState2MSK!y-Itree02!sSO!#7]D1I!sHC0!zt;?!s<2>!tO$!sE+:fetch_word!#7MA2!t0Z8is_ecallI!wsM0!}:BDecodeC:d!s-$_any!yh[!|N$ast8sf_congTK!u\Y>machine_result01I!snY=!sn'state!#<&3!#I&-!#Oe=modulo!#3[[ExecF4evtF!|oN5!sRG;branch_cond01!#6hH6bv_eqb!xPk1!#9&D2w0!#9u@6bv_!#[I\!ta+<sf_!v/&pc!#Ny<eqb!#TS76!#Wm$!tTZ7ZBridgeBinr64!#d7'_lit!sxb:zr_mod!}M$!#C549SatDivModCZ!sM$!#Pk$!#R='!#HIC5!#GvD1!#GvH5!sMI3!t?E7!}B=eqb_eq!#?gM1!#]J;trans!#?Zhd!#?ZW!#;W,=!#D#&plus0!~ZT2!#_$;4neg!{V95proj!#JL+4Bool!s'$=negb_true!#]#$!sb63no!#YY<7eqb_neqC>!#Aqw!sq&6mc_71c!#7x73and!#kc[!#B6$7outside!|PF3!#3U;sym!y,aC!y,'!#pj,!w>=add_0_r!#5Q<sub!sd=sub!sd$!y#5>!y#$fals!y$%!xF~!xF&ec!vVV!#P51land_3!zC~!zC+4!#3Kb6v!#3I^4StepD!#9h'!yI'!#<@\!z;&6w0_lit!v`~!v`&6e4C3!#>_$7tactics<f_equal_help!#9#D4!{==div_mo!|D=3mul!sC=di!#S_<=mod_pos_bound!sMAneg!sM25!u>$8PreOmega1Z;div_0_r_ext!sL>mod!sL+!xMY9LiaTuning9zify_don!#5=F7!#ig75False!#a;7!wj23".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Section CANSEC1. Context {rc : runConstT}.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition memcpy_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (a0 a1 a2 : word) (src : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned a0, bv_unsigned a0 + bv_unsigned a2)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ rw_cells asegs m' (bv_unsigned a0) [CB (Z.to_nat (bv_unsigned a2)) src]
    /\ bytes_at asegs m' (bv_unsigned a1) src.

Section Proofs.
  Variables (RNG : footprint) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (src : list byte).
  Notation S := (bv_unsigned a1).
  Notation D := (bv_unsigned a0).
  Notation n := (bv_unsigned a2).
  Notation W := [(bv_unsigned a0, bv_unsigned a0 + bv_unsigned a2)]%Z.
  Hypothesis LEN : length src = Z.to_nat n.
  Hypothesis AB : (0 <= S /\ S + n <= 2^64 /\ 0 <= D /\ D + n <= 2^64 /\ 0 <= n < 2^64)%Z.
  Hypothesis SEP : (S + n <= D \/ D + n <= S)%Z.
  (* [comment removed for export] *)
  Hypothesis RS : rng RNG S n.
  Hypothesis RD : rng RNG D n.

  Notation POST := (memcpy_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 src m).
  (* [comment removed for export] *)
  Notation ST pc mm x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 :=
    (MS (mkR ra sp gp tp x5 x6 x7 s0 s1 a0 x11 x12 x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None mm (seg_rom asegs)).

  (* [comment removed for export] *)
  Definition INV (m1 : word -> option byte) (bs : list byte) (P : Z) : Prop :=
    bytes_at asegs m1 S src /\ u8arr asegs m1 D bs /\ copied src bs (Z.to_nat P) /\
    mem_inv asegs m1 /\ munch W m m1 /\ wmono asegs m m1.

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
    evtF asegs RNG POST (ST (AddrA.f_memcpy + 0x3c0) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP RS RD.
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
    evtF asegs RNG POST (ST (AddrA.f_memcpy + 0x394) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP RS RD.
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
    evtF asegs RNG POST (ST (AddrA.f_memcpy + 0x38c) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP RS RD.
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
    evtF asegs RNG POST (ST (AddrA.f_memcpy + 0x340) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP RS RD.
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
    evtF asegs RNG POST (ST (AddrA.f_memcpy + 0x68) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP RS RD.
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
    evtF asegs RNG POST (ST (AddrA.f_memcpy + 0x338) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP RS RD.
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
    evtF asegs RNG POST (ST (AddrA.f_memcpy + 0x60) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP RS RD.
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
    evtF asegs RNG POST (ST (AddrA.f_memcpy + 0x2ac) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP RS RD.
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
    evtF asegs RNG POST (ST (AddrA.f_memcpy + 0x17c) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP RS RD.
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
    evtF asegs RNG POST (ST (AddrA.f_memcpy + 0x15c) m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP RS RD.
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
    evtF asegs RNG POST (ST (AddrA.f_memcpy + 0x12c) m1 x5 x6 x7 xa1 xa2 xa3 (Z_to_bv 64 15) x15 x16 x17 x28).
  Proof using AB LEN SEP RS RD.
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
    evtF asegs RNG POST (ST (AddrA.f_memcpy + 0x120) m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP RS RD.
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
    evtF asegs RNG POST (ST (AddrA.f_memcpy + 0xa4) m1 x5 x6 x7 xa1 xa2 xa3 (LW w) (Z_to_bv 64 17) x16 x17 x28).
  Proof using AB LEN SEP RS RD.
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
    evtF asegs RNG POST (ST (AddrA.f_memcpy + 0x88) m1 x5 x6 x7 xa1 xa2 xa3 (LW w) x15 x16 x17 x28).
  Proof using AB LEN SEP RS RD.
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
    evtF asegs RNG POST (ST (AddrA.f_memcpy + 0x1ac) m1 x5 x6 x7 xa1 xa2 xa3 (LW w) (Z_to_bv 64 18) x16 x17 x28).
  Proof using AB LEN SEP RS RD.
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
    evtF asegs RNG POST (ST (AddrA.f_memcpy + 0x198) m1 x5 x6 x7 xa1 xa2 xa3 (LW w) x15 x16 x17 x28).
  Proof using AB LEN SEP RS RD.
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
    evtF asegs RNG POST (ST (AddrA.f_memcpy + 0x240) m1 x5 x6 x7 xa1 xa2 xa3 (LW w) (Z_to_bv 64 16) x16 x17 x28).
  Proof using AB LEN SEP RS RD.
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
    evtF asegs RNG POST (ST (AddrA.f_memcpy + 0x21c) m1 x5 x6 x7 xa1 xa2 xa3 (LW w) x15 x16 x17 x28).
  Proof using AB LEN SEP RS RD.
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
    evtF asegs RNG POST (ST (AddrA.f_memcpy + 0x74) m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP RS RD.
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
    evtF asegs RNG POST (ST (AddrA.f_memcpy + 0x50) m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP RS RD.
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
    evtF asegs RNG POST (ST (AddrA.f_memcpy + 0x48) m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP RS RD.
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
    evtF asegs RNG POST (ST (AddrA.f_memcpy + 0x18) m1 x5 x6 x7 xa1 xa2 xa3 xa4 (Z_to_bv 64 1) x16 x17 x28).
  Proof using AB LEN SEP RS RD.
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
    rw_cells asegs m D [CB (Z.to_nat n) junk] -> bytes_at asegs m S src -> mem_inv asegs m ->
    evtF asegs RNG POST (ST AddrA.f_memcpy m t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3).
  Proof using AB LEN SEP RS RD.
    ltac2:(KReplay.run1z (kr_t_F_memcpy ()) [] "#%Bsp%1p%2p%3p%4p%5p%6p'2g0000S10g000PS11g0013S12g001QS13Q!s%$g0026S14O1O1S15O1S16!s2%7O1g002[g003`S18p,1mg0051S19Q12Q!sh'Q!sW':O1S1;O1S1<p,2a0O2S1=g005[S1>g006;S1?g007?g008CS1@Q19Q!sS%2O2S1AO1S1Bf0O2g008cS1CQ1?O1O3O4g009CQ!tS%!s\,1O2S1Dp,3srcO4S1Eg00:G!sM&O2S1Fg00;JQ!tM$<RS1Gg00=2S1HQ1HO2S1Ig00=PS1JQ!s9$Q!t~$>0S1KQ1=Q1AO2S1LO4Q1CQ1IO1O3S1M!t&%g00>MQ!s4%!s8$3S1Ng00?P!tM+g00@X!s4&!sI'Og00A[!u?+=Q1Bf5f4O6g00BhS1P!sA,f5!um$Ci!uV%f6g00E3S1Qg00EQS1RQ1BQ1Rg00F0S1SQ1Rf0g00FJS1TQ17!v4&2S1UO3i201npB012!sI$jQ!sV$!sg$UO3!s4$Hg00GUS1Vg00H2S1W!uu&Xg00HPS1YQ1UO1S1ZO3g00I0S1[!si$H!sr%O1Q1Y!so%O1!s?$Rg00IU!s9%Q1Yf1!sI$f0O1!t@&Rf1f0!st$J2!s1$2O3i211y!tw$1i221x!s1$2S1\!tz$Xg00JU!sv$R!wx'@Q1Hf0!sN%!tQ$HQ1VQ1Wf0O2!sd']g00K:Q1AQ1Ag00KgS1^!sO$AO2O<S1_Q1UQ1ZQ!s<&ZO2S1`O<g00LA!vI'UQ1B!vI'!sR$XO3S1aQ!u}@\!t#'`!u6$]Q1AO1Q1_O<p,3LENO4S1bQ1ag00Lh!w#&cg00MMS1dQ1W!tZ&eg00MiQ!wZ+fg00NKg00NeS1gg00O@S1h!sF,i!tu'XQ1AO3O2Q1gQ1d!uw$WO2!sD-WO3O!}2$j!s5$Hg00O\g00PDS1k!~;$!~x&lQ1kQ!~<%!|h$nQ!t?&lO2S1oQ!t}&mO2!s?%g00PbQ1l!s9$S1pO2pB1000S1q!s/'r!s['!si$sg00Q?S1tg00Q[!s`%f1O3pB0000i232Ha!x>$3S1uQ1sQ1t!sf'pO2S1v!s}%pB1!sI$wf1Q1^g00R?S1xg00ReS1y!t='O2Q1oeS1zO1S1{Q1q!yd'>g00SFS1|g00T2g00T^!v4%UG!s-%V0!s-&Q!v9%2g00VoS1}!s=%WXg00X7S1~O1O2O3Q!s?$Q1~O2!{P$XVO2Q1CQ1|!{m%0!s0$g00YB!sg%Y`S20Q1Hf2O2f1g00Z>S21!ye$!~m$Z\S22!s5$g00[:S23g00[^S24!s;'\IS25g00\hS26Q26g00]HS27g00]hS28Q!sQ&Q25Q!sG$Q!sB$^LS29!tR%_7S2:!u,$!xn&2S2;g00_ZS2<Q!sA&4O2S2=!tb$`AS2>O7g00`aS2?Q26O1Q!t79Q!t2$Q2=Q2<Q2;O4Q2>O7O8g00aC!sW,7O2S2@g00aef0f2!x8%bWS2Ag00c7S2B!{+%!s6%Wf0f2O2Q2BO3dg00dC!tp$Wf1O3O4S2Ci244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!z,$7i284__x!#3S$8!y?'SQ1H!#4n$S2D!s5+2O3!zE-7!s+$8f0Q1Zf4f7O3i297__arith!t9$9i2:7__sat14!s7$:i2;!s7&3!s7$;!s='<3z12!s3$<i2=3H!s3&=i2>4cstr!s4$>i2?4LEN0!s4$?O4Q1TQ17f6!zf$db!#9o06f5O6O6!zW$f6S2E!#9`&Q1~O3Q1QQ11Q1<O1S2Fg00g>S2Gp,2a1g00hES2H!#>E'g00hmS2I!#35&2JO1S2KO1S2Lg00iRS2MQ2LQ1kQ!sK-Ng00j5S2OQ2LQ2NO2O3S2PO2S2QO2S2RQ2F!xS$Ff0g00jhS2SQ1<g00kNS2TQ1D!s[$S2UO2S2VO3i2@1b!wm$@Q1^Q2FQ2V!y>&FQ!sb$Q!s]$g00kl!s4$!t6$W!~n$2VO3e!sR'R!s5%g00lRS2Xg00m:S2Y!us'mfS2Z!uF$<Q2PO3S2[O3S2\g00nQS2]!sN$!uK$PO3O6!s|'\Q2VQ2Fe!w7$oZS2^!wV$3RNGg010ep,2rap,2spp,2gpp,2tpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1p,1Fp,2fcp,2a0!te$p,2a2!xW%p,1mOGS2_g012H!tL:t0p,2t1p,2t2!t[0!sv12a3p,2a4p,2a5p,2a6p,2a7!u'Y2t3p,2t4p,2t5p,2t6OOp,1!x3'!#:8%3!yb$!s/'!s%+!sA2!sD&KO1!s$,S2`!s3/aO1S2b!sG-2S2c!vU$Q2?Q2FO1S2d!#F}$13IS2eQ18O1Q2M!{f$:O1S2f!{A&!tN5!s/%!sA+!tx/!s8,!|=$g!t\%hO1S2i!t}/!s>%j!s95kQ2OQ2fQ2k!|J%lg014QS2mQ2Y!tm&!tV&!}$&nO1S2o!tz$gO1S2p!sg$!s7%j!#:P%2M!s8'IQ2n!s^%q!sN-i!sN'PO4S2r!wT$5O1S2sg015=S2tg016>S2u!{[$!s+?g016k!w#&vg017XS2wQ2F!xa%2Q2vO4S2xQ!s;'a5!s;&!s8+t2O2S2y!s{'v!s?+s7!sf+z!sV-gpO2S2{!tY1!s\-3!t/3a1O2!sN43s11!sO&O4S2|O4S2}!sY+raO2S2~!uk7!t8,a7!t83s!t872s9!t7,30!un,0O2S31!u><!vG'S32!s;%!#5a$!sO4t4!sO+3O4O4O4Q2d!w{=!u6-6!u640!u688!u6+!tC,p!sP,!sV44!wH42!u/8!wp'!v8%!tU-pO2S35!u4As2!t44!vo$6!sQ43s10!wH-7!tO,1O2S38!t0<!z~+39!t3,4!uA8!ws,:!uF';O4!#5G6!#35%bO1S3<!~f+3=O2S3>!#4`%dp,1mQ!#4S%O7Q1^g018:S3?Q11Q2fO1S3@O1S3AQ2wQ3@Q2lO2S3!#B0%3Ag018\S3CQ18Q2cO2Q3BO3dQ1^Q2Ag019^S3DO2S3E!#B_&1:>S3FQ2lO1Q3D!sR&3?Q1Gg01;>S3G!#St$3HO1S3I!tD$HQ1JQ!s?$Q2rQ2sO4O2S3J!tR&Ig01;jS3K!s{&JO3dg01<[S3L!v[$Fg01=dS3Mg01>lS3NQ2t!wP1}Q!}8+30Q!|8+!{u'f!x]$OQ!{\%S3P!{_%3;O4S3Q!wA$!vo;O2i2A1tpB012A!#=k$f0O5g01@3S3RQ1QQ1Hg01@OS3SQ1DQ2sO2S3T!s<&oS3U!#>5'Q2_!u0S!y%%!u6%VO2S3WQ!}q/!yP+!u5<4i2B1z!u5$BQ!#?i,!tZ$!tWTQ3TO2S3XO2!vj+YO4S3Z!vm,[!t^>Q2MQ!#<'4!#;w-!s8/!s22!sJ3;!{t%\!{}']!s,%^!#<#2!s$3S3_!#<7%3_O2O3S3`g01B2S3ag01B^S3b!#;\%!#;w-!s~$!#;w,W!sA-\!sA,12!#<Z$3c!}}0!u;&6!tV1dQ2OQ3cQ3d!tV%eO4S3fQ2sQ2tQ!vg&2A!{f%CPS3g!wH$X!#3,&WO2S3hO3S3i!#3@9!#?a4`O1S3jO1S3k!tX/l!s1,mO2S3n!#BZ5!#41-oO2S3pn010!s#$20000S3q!#4B;Q!#4,'3`O2S3r!#4,&Q!#4$$3>O2Q3rO3dQ!#3p&Q3FQ3`!#3k/!#3S3!vK$!#3S$s!#3S&Q3K!s^&s!#3N$D=S3t!{1$MQ!#3A$!vy%f0!~P;!#]$$S3u!wD%Q!w?'g01EFS3vO3g01EkS3w!s>$>Q2ZQ3c!s2$eO3O3Q!s?,!#KM$!~q$xO3!vO-101Q3qg01FPS3yQ3iQ3=Q3mQ3oQ2s!y'$e!#]7%3mO2!s1'oO2O9O4Q3RQ3iQ2A!#7N$!~}%z!vV'if0O3S3{!s3${Q!#4/4!yq/f1Q3nQ!x:3!#3S<C4KsalpB112Cf1!tA+Q2BO3!#_8&!#\c,W!#f=$Q3hO2S3|O3S3}dS3~Q3}!#69$Q3|!#Sh%2Ag01G]S40!sZ'XO2S41!uT$4!#UF$!#4v$f1!#a$$!#N%$AQ40Q41!{v%43!sN$g01H:S44Q1H!sA$H!sP+f0!sO&5!sw/0Q3Tg01HVS46!s1%IhS47!#7v$Q1bQ1aQ1cQ1eQ1fQ!#^|+1K2S48!#8D'49!#]:&DO2S4:!s4&!sB%;!s4&3TO2S4<!#V7'000S4=Q1nQ1rQ1uQ1wQ!#]:%!#[~$!#[|&Q!#[^%Q!#[W'1KcS4>!#Yn8!#Z,=g01LGS4?!wq'S4@g01LjS4AQ!s<%!u#%B!#ZM%!#Zz@4Bg01MQS4Cg01N8!s9$!t%%lO2Q1<O3!#[<&7Q2@Q2C!#Z4$!#Z$$!#Yw$Q1g!#b=%!tG%DQ1d!w=$pO2O2f!#X+$9!#Xh$!#Xt0D!#Y3%!so%DS4E!#Y%$!#Xz$!#Xr$!#Xj%3O2S4F!yI/3T!uu&G!z{&!#[1$g!yA,!z9&H!sF&SQ1Hf2f1O3S4I!x$'JQ!#[W$!sX%2f1O2S4K!sX$S4L!sL%Q4L!sd&3f2O3S4M!s>%g01N[!t4%f1n20!}9'1!}:$000i2E1m!za$E!#l=$S4N!tv&4J!}:$E!s+$0S4Of!uH&!tn%P!}7&!u[%3S4Q!#>;2!#=?&n!#=?L!#RD:!#;,/nO1S4R!#;/-O1O1S4S!s95T!#<v%4TO!v5$UQ2mg01O;S4V!#<q5!si$!#Qj/4RO1S4!#<y&4W!sD+L!#=7&L!xR$O3S4XO4S4Y!#<K%!#A0I36!#@u&4Z!#Da,4[!#WE9!#<6+O2S4\!#;UE4UO2S4]O2S4^!#;X0nO2Q4]!#;X24U!#;X&S4_!#;[8!u[$O4O2S4`!#;[-!sa$4`!sa$aQ!#H%&!#;\,!#G/$!u,;!#;]%AQ2XQ4Vp,2a0Q!#^U'4XO3O3S4b!s>$g01OgQ2FQ4b!vC'!#v`$!|}$cO2!sL'PES4d!sq&L!sk$g01QN!#N_$1O6S4eO5Q!#H4$2FQ!#bn$0!#`W$4fQ!#ag+!#`~,=!#a]$4gO2S4h!#80%!#aX&4h!#aX5=Q!#aK%4h!#aK+4f!s5&2XQ!#aA$0Q2[O3S4iQ!#a%$0!#a%34iQ4h!#a%$!||3!yI&!v{9!||E!#CM2!s2+hO1S4!#[r44k!s95l!||'l!{w%mQ!#\$'!#[H+!t#%!#\-$4!~%$oO1S4!}</k!}<04!#G/,4j!#[s-4q!|{7!s+5!#[7%!wb%!#TT$yQ!#Ze${Q2|O4Q2~Q!}6/!#S19!#472IQ3!v70S4r!s1,sO2S4t!}WGmO2S4u!#F-14\O2Q4u!}T4m!#F-@!v1$!}Q%v!}Q0mO1Q4v!su$!}N4!v]D3O!vU8S4w!vX8!um;!~?+!{,$f0!}0+1HQ3S!|5$!vT$x!s7$!#R4@!tu8W!xLM!tr<4!#R$E!yy=!yK%4xO2S4y!z+JS4z!ta>!#R0A!}h+!#;u1!~12!zy5!s/%4o!zl%{!{-1|!s3/}!sB/!s$7S4~!~X'~!~X$50Q3ag01RZ!}z'!~=/}!#RF;!tF$!sA&!#R>-!uU8!u1%!tZ451!#RR%5!sq$S52O4S53!#30%!w1&!#RR&SLS54!#N<%4yQ3hO3O1S55!#m/8!tO/!#R<&S5!#Sy057O2S58!sg6!~{-59O2S5:!#R<15;!#34E50O2S5<!#342tO2Q5<!#34250!#34@!v5$O4O2S5=!#34-!s^$5=!su$!#R70!v^%!#R7B!#R4%!vy0vO3O1!#Qn%4t!#R/+52!#R/,4tQ!#Q|55;Q3yQ55Q4sQ57Q59!#Qw%5!#Ql&57!#Qw'59!#Qw+55!u~$!#Qm&55f0O3S5>!s3$>!#3h5!y4/f1Q58Q!wk3!#Qm<F4Kd!#Qm%F!#Qm'5!#Oj$Q!#QE9Q54Q!#QC'4yO2S5?f0O2O1S5@!#QE=!s]%5?!#EQ$1S5A!t5%!#QE$5?!t/15O1S5B!#QC04xQ46!s+$7!#6v$!#Q9:Q48!#7?'5C!#Q4&=O2S5DQ!#Q%'4x!$0^&!#K|%5EQ4Ei2G!#MU%6pB212G!#MR?5F!uV24x!#CV$5GO1S5!#M:$S5Ig01SjS5JQ5I!sU'G!{K$S5K!#L|%5KQ5I!#Lp'TEQ5GO1f0O4Q5KQ!#ND2H!sc$g01TfS5LQ4IO1!u;'MQ5LQ2DO!x='4K!t7&N!t7'NQ5LQ4M!sY'g01U?!#N->!|-%!s+$2S5O!t[&5M!yN$1!s+$2S5P!wh%!#N%%5QQ5!#OE%!v2&3S5RO1g01U`p,1mfJQ1Wp!#|'/0!#|X4a4Q4yp!#|8-t3g01WES5SQ1E!v0$!$>,-JO4S5TQ1gQ!$'O'JQ1@Q1WO!td$U!sX$F!s+$NQ1OO2S5VO2S5!wz$XO2fHQ5SQ5TQ5XfD!s1$UQ5WfCQ5SQ1FQ5VfG!s1$NQ1O!#75$W`Q1M!{u%!{m$2!#lh&7O1!u_$1O1O2!$7$$!vb'YfE!#h|$O4O4S5Z!{/=9Q!#XT6p-0!s%/!wX$!#Xf20Q1Hf1O2S5[!#Xk&Q23!#WZ7!#X}8g01XeS5\!sB7f3O6!s]:Q!sX:4!sXT5!sXT6!sX=!#ZM@@Q4CQ2=O!#Z3$S5]!t0;7O6O7!s$'S5^Q!$7Q&!tE]4@!tE+_Q5]O7O8!#[Z:!yV$7i2H4__p!}H%Hi2I4__p!#:d$Ii2J4__p!#63$Ji2K4__p!#DM$Ki2L4__p5!s4$L!yZ7gf1Q1gf2Q1gf3Q1gf4!$A'&W!~}$5O2!s$'!s?+!#5F%`!sM&!z0$a!#6X,!$7i&H!s+$I!s+$!#ZD$K!s+$Lf0Q1hQ1A!$?j$5b!so$L!s4&cQ5D!s7$KQ1DQ1AO2!s?&dQ4:Q1Ap,2ABO7!v=$!#^K5S5e!s/$DS5f!#7o:!#;%%1D!#9x&Fp,2a1Q3V!#9r&g01YIS5g!#GS+1D!#T]$1g01YeS5h!s3$O1O4!tx'!v3$ig01[7S5jQ1DO1O6S5k!t<'A!t<02!t<-Q!t70A!t7%2Q!t2%2!$@Q$1[XS5l!$Eb&S5mg01\5Q1A!t4%n!t4'=!t400!t4<=!#V|%!t4&0!u@$4cQ5jQ1=!sz%oO!zO%Fi2M1H!s1$M!s7%!s+4M!t1$F!#?6+3D!#?6>@!sF$!#>t9A!sc%!#>d5B!s]/0Q4xQ!#<|-!#;h$S5pQ5JQ5p!#<d+!#=$$!$Gg%Q5qQ5p!#;N'\V!#<d,qQ4NQ4OQ5QQ5Rg01]8!#:V`Q!#86=5CQ5EQ!zb&!#?Y;Q5kQ5nQ!wQ,!wLGn0112@01!#En$f0O1!sJ-@ODQ4gg01^]S5r!xZ&ODi2N3sf!#g]$NOD!s-$C!t;-C!s81012C!w#&3i!x[A42!x[>43!x[/!#n`/5!x[13TQ!#i,-!#B&$Q5OQ5PQ4PQ5LQ4QO1!#f[:p!#|t[!#QU:!s;&;!#MD+s!#Mx-!s$7S5t!#Q7%5t!#O[$uQ3aQ!#|U'1kQ2KO1!#Pw+!sy$!#Q:81:!sA%S5v!#Q=+4{O1S5w!#Ph&w!sG%xO4S5y!#|<5!#Le$!#4;%hO3S5z!#|-813Q!#PN$S5!#T0'S5|O2S5}!#\o82IQ2aO1S5~O1S60!s[+61O2S62!#Pa163!#PaFuO2S64!#{w2pO2Q64!#Pa3u!#PaAy!#Pa&65!#Pa/uO1Q65!#Pa%!#{?0!vG&v!#zv+p!#P-,x!#{7-p!#P-663Q3yQ5zQ3oQ5|Q61!#P-&x!#O{&|!#P-'61!#P-,zQ!#P-/zf0O3S66Q2AQ66!#zuD5}Q!w83!#P-<O2K!#=Y$O!#P++z!#P+@40Q1!#|i$67!#z;@!#:[&68!#Oo%NQ4Of!s>&f1O3S69Q!#{w%!sQ$3S6:!~1:5}!~184UQ!#oC'!#n];!{+,O2S6!#Wv:!#nG15}!#nG'4_Q!#mP>!sx;!#b7+!#m5$Q!#lD%g01_ep,1mfG!#9`Hp!$JL3t3Q!#M58GO4S6<!#M5/G!#M5,6=Q5!wX$>O2fEQ5SQ6<Q6>fA!s1$=Q5Wf@!#Lw+D!#Lw+5YfB!#L?+!#;+<!#Bk$!#:x@!#9e%O!#9e,O!#9_,O!zF,!#9_?67!#9_=68!#9#-69Q5LQ6:!#9#;62!#n^U!#8|:!s8%!#xZ$S6?O!#8e26@!s95A!#8x%6AO2O3S6BQ2mQ!#x\'!{3%4nO1!#8}-!sn$!#8}+!$KE-!tD$!#xc,kQ14!sa&!s4+!t7%CO4S6D!#np/!$:4$!s2&4Q!$DT'37Q!$CP'!$C5&!#u>,D!t#,S6EO2S6FO2Q!$C3'6!zY$H!}Y:!#9&+O2S6I!#8nE6BO2S6J!#8n162O2Q6J!#8n26B!#8n@!ux$!#8n$K!#8n-!s^$6K!#n_>!vLJ3O!v%+!#lZ%!u\;!#yg41!#yg+6CO3S6LO3Q6FQ!#y:$1Q2L!s>$!#y%,g01aJS6MQ3vQ2H!sG&2S6NO2Q!#y43!w}-O!#y-&S6P!#ys%3h!sX+Q6Mf0Q!sk$!sP,!#zB&!xv+W!sH$O2Q6P!#yt%6OO2!sG,3|!sG&S6Qg01bQ!sY+!#yF&6Q!t-$!#z1&6MQ3h!tE,eQ3vg01cbO6!vA%Q3vQ6LO3S6RQ4d!ui$!v/&!sw+RQ6O!#z?8!zP&!wS9!#z?G!$Aw%6!$'o46!$'o&6!$'o$6U!~40!#n=-6!$'j&5vQ!}J%V!#y<P!w&%!#ue66WQ2~Q3Y!#r9$!}=%Xp,!$MM:!#CI$Y!}E/Z!}EGUO2S6[!}E3IO2Q6[!}E4U!}EBV!}E+\!}E0UO1Q6\!#x~D!#xQ$!uj/!xT%Z!}%B!y?$!#xQ&!y@3X!sj>!#?o/!tX/!wD%!#vW&!tX+!#5X5!w90]!#@3H6Z!#@3C!t[5!$O,&!v5,]!#@OSdgQ1Bp,1mfH!#@R4Q6F!#@U5!#f_0fLS6!$A+$RQ1@Q1@Q5mQ1A!#G6%1R!#Tl%1@O2!#?T;!$>:5!#dU4!#dK-!$=t@fiQ!$q'$4@O3Q2<!#ae+!#`<@!#?y%1HQ5l!$A]%f0O3!#^X$f0Q1A!#T@%!#]U5!#Ae:O8!#Cg9HO4S6_!#Cg/H!#Cg-`!#Cg%aO2fFQ5SQ6_Q6afB!s1$`Q5W!#Cr$!#Cg$E!#Cg/C!#CgE!#h}3g01gL!$CP&!#m$+2s!#IF%b!#ne$1!#_e$Kg01gmQ2sg01hJ!$D/'6cO2Q3TO!$rw'g01hg!s|+4DQ1gQ4<Q1hQ3T!s:$O2S6d!sR+iN!sR+1h!tJ&!#cF$!s4$3TO2Q1d!$@H&!#cA&g01j5!s_+6b!tv&6c!u1$!sJ,[!sJ53TQ1D!sJ'!{x%kA!uE,eeQ6ef4!{3$xQ!$|?$!u+%Q4DeO1Q6df1Q1tQ1sf9f0f1O2i2P1!$}P$PQ1sQ1v!yU$Pf:Q1zO1!#m$H!#lvCg01lL!#i<T!$y~$!#i<'O6!#j2'!#n,9!#jTD5_!#jWDA!}7,O7O8!#jSB!s+$H!s+$I!s+$J!s+$K!s+$!#j'7SQ1H!}g%3g01m!#xt%!#j>4f5Q1gQ5af6!#j<05`!$HN$f2!yk,!#j4O5bQ!#iv$!#ic&fC!#ie$8!#364i2Q2z!${V$Qi2R2H!$IV$R!tW'iO2ei2S2H!v9%Si2T2H!${d$Ti2U2H!${P$Ui2V2H!#4>$V!sh%!s+$!#NF$!#4D-!#Nd$!#O1>Q!#7h$!#D+&O1S6fQ6fQ6EQ1KQ5i!#E0+!#7}%2F!w%&6f!#7}~!#7}0mMS6g!#8$&!#h,$!#Fo+h!#88$!sG%!sM,@O3Q6h!$NB'!#8NJ1Kf0!uk/K!s8&WO2!#N4-!#8h+D!#8hVOEOD!#SJ%N!#SRB!#gB9!sJ%@!#fwH!sj:C!sj'Q2UQ5r!#og%!tg'i2W2CP!s2$Wi2X3DST!s3$Xi2Y2W!t:%Yi2Z2MU!s2$Zi2[2M!}o%[i2\3SRC!s3$\i2]4DST!#|I$]i2^4junk!s4$^o").
Qed.
End Proofs.

Lemma memcpy_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (src junk : list byte),
  bytes_at asegs m (bv_unsigned a1) src ->
  length src = Z.to_nat (bv_unsigned a2) ->
  rw_cells asegs m (bv_unsigned a0) [CB (Z.to_nat (bv_unsigned a2)) junk] ->
  (bv_unsigned a1 + bv_unsigned a2 <= bv_unsigned a0 \/ bv_unsigned a0 + bv_unsigned a2 <= bv_unsigned a1)%Z ->
  mem_inv asegs m ->
  rng RNG (bv_unsigned a1) (bv_unsigned a2) ->
  rng RNG (bv_unsigned a0) (bv_unsigned a2) ->
  evtF asegs RNG (memcpy_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 src m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrA.f_memcpy) fc None m (seg_rom asegs)).
Proof.
  intros until junk. intros SRC LEN DST SEP MI RS RD.
  eapply memcpy_body; try eassumption.
  pose proof (rw_cells_bound _ _ _ _ DST) as B. cbn [cells_size csize Nat.add] in B.
  pose proof (bytes_at_bound _ _ _ _ SRC) as B2.
  pose proof (bv_unsigned_in_range 64 a2) as R. unfold bv_modulus in R. cbn in R. cbn. lia.
Qed.
End CANSEC1.
