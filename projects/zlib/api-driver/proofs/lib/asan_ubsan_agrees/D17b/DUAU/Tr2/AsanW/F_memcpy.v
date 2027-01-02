(*                      (           's              e1, Sp kits under       ) (api r2         , ASAN+UBSAN pin                     , lps         ):                               ,                
   11-15 ASan+UBSan text D17b/Both/AsanW/F_memcpy.v (            unreplayed edition, md5                                 ) by                    e1: module paths
   only (D17b/Both -> D17b/DUAU/Tr2, AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USpX -> DU/Tr2/PSpX). Image values: see
   the RETARGET notes below this header (none yet = the 11-15 values). *)
(* reloc14 d411dacbd8c5423ca3791c14cf5a3932 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (dslasan) *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StrwF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_F_memcpy () := KReplay.lz_vm "#$,SI47Corelib4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K!si+7Numbers7BinNums1N02!sD=8positive!sKI3C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees3Lib4Step8rw_cellsC<!sqZ4D17b4DUAU3Tr25AsanW4AImg5asegsC!vL@;bv_unsignedK!w>A2I!uc_5Cells4cell00K!spk5C56Stdlib6ZArith6BinInt1Z6to_nat!uJB1!x/`3Mem8bytes_at!spd7mem_inv!so`5Frame:munch_refl!|[=prod00I!|8=Z!|V/!sd81!wE<3add!u?f5!u?$!v0gwmono!v0$!teg!st$!x`aArrAu8arr_of_!~c+!syc5!sy$!sm\6Common6StrFun8copied_0C!xu15Logic8eq_ind_r!yy<3nat!yx/!sc-2eq0!s}3!s_,6lengthC4!yt&9micromega;ZifyClasses;rew_iff_rev!zG=max!#8\=Z!{&>6of_nat!tTB5mkrel!v@87iff_sym!t034Znat5Nat2Z7inj_iff!t3Eapp!sK68ZifyInst@!t{%_!#5M$_eqK!w=;1!t:B7!vu&!u+>9is_nonneg!v[<2le!sB<8max_spec!y19or!yK:3and00!tA>t!sB<>pow_po!u,'!y$@2!yc=pow!th84True!ti>:pow!tI&!|<<:comparison!sp>7!sL%eI!x35:ZM!x>,!s\$!~Y$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!wS@3!t6K2K!#45?!sEB1!vBN!sR76VarMap1t!u#8!sD,2!sD@1I!sD?!x675Tauto8GFormula08I!vMC7!sQ'0C!su;5eKind!#>x<uni!t\?4kind!vD8!t|34K!t|L1!y]>5PExpr!zzF3Op2!z-/!uO8!sF=6option02!vX<8B!t~&C!ye@CZ!sT$Checker_sou!w5?bool!#Bi>!sF$1!t@A=!t@0C!y}<4find!#>}iB!#@d&_CB_!#=h%!t$i6!#@#$!#Ad_8PropExec6v_andi!#M>@9bv_!#M<2!#O~<1K!#QYC1!t>ADZ_to_bv_obligation_!sYB7!sY&!#91;4land!sjBbv_wrapC4ELinuxProcessSemantics5Riscv3Sem5alu64K!sN@5Instr5aluop0:!szA7Prelude4sext!xGi8alu!xI%!su[4LibA5StepF<sf_evtF_stepC=!sw[!#TZ58F_memcpy7CANSEC1;!s5%_post!#Kse3mkR!voi7seg_rom!xdHinstr08!tH`6MState2MSK!ySItree02!sSO!#8<D1I!sHC0!{A;?!s<2>!tO$!sE+:fetch_word!#8+A2!t0Z8is_ecallI!wyM0!}_BDecodeC:d!s-$_any!yta!|m$ast8sf_congTK!ubY>machine_result01I!snY=!sn'state!#<g3!#Ig-!#PJ=modulo!#4$aExecF4evtF!}%N5!sRG;branch_cond01!#7AH6bv_eqb!x\q1!#9aD2w0!#:T@6bv_!#\^b!tg+<sf_!v;&pc!#Op<eqb!#UJ76!#Xd$!tZ`7ZBridgeBinr64!#ev'_lit!s~h:zr_mod!}q$!#D849SatDivModCZ!sM$!#Qn$!#S@'!#ILC5!#HyD1!#HyH5!sMI3!t?E7!}`=eqb_eq!#@XM1!#^M;trans!#@Knd!#@K]!#</,=!#D|&plus0!~~T2!#`7;4neg!{n95proj!#K[+4Bool!s'$=negb_true!#^6$!sb63no!#Zh<7eqb_neqC>!#Bb~!sx&6mc_71c!#8Q73and!#mWa!#C#$7outside!|iF3!#3z;sym!y@gC!y@'!#rv,!wQ=add_0_r!#5|<sub!sd=sub!sd$!y:5>!y:$fals!y;%!xY~!xY1ec!vc\!#QX1land_3!zc~!zc34!#3~h6v!#3|d4StepD!#:U'!yi'!#=9b!za&6w0_lit!vy~!vy16e4C3!#?e$7tactics<f_equal_help!#9sD4!{j=div_mo!|q=3mul!sC=di!#UD<=mod_pos_bound!sMAneg!sM25!u>$8PreOmega1Z;div_0_r_ext!sL>mod!sL+!xZ_9LiaTuning9zify_don!#5vF7!#kd75False!#c87!wp23".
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
    evtF asegs RNG POST (ST (addr! (AddrAU.f_memcpy + 0x3c0)) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evtF asegs RNG POST (ST (addr! (AddrAU.f_memcpy + 0x394)) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evtF asegs RNG POST (ST (addr! (AddrAU.f_memcpy + 0x38c)) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evtF asegs RNG POST (ST (addr! (AddrAU.f_memcpy + 0x340)) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evtF asegs RNG POST (ST (addr! (AddrAU.f_memcpy + 0x68)) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evtF asegs RNG POST (ST (addr! (AddrAU.f_memcpy + 0x338)) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evtF asegs RNG POST (ST (addr! (AddrAU.f_memcpy + 0x60)) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evtF asegs RNG POST (ST (addr! (AddrAU.f_memcpy + 0x2ac)) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evtF asegs RNG POST (ST (addr! (AddrAU.f_memcpy + 0x17c)) m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evtF asegs RNG POST (ST (addr! (AddrAU.f_memcpy + 0x15c)) m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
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
    evtF asegs RNG POST (ST (addr! (AddrAU.f_memcpy + 0x12c)) m1 x5 x6 x7 xa1 xa2 xa3 (Z_to_bv 64 15) x15 x16 x17 x28).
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
    evtF asegs RNG POST (ST (addr! (AddrAU.f_memcpy + 0x120)) m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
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
    evtF asegs RNG POST (ST (addr! (AddrAU.f_memcpy + 0xa4)) m1 x5 x6 x7 xa1 xa2 xa3 (LW w) (Z_to_bv 64 17) x16 x17 x28).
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
    evtF asegs RNG POST (ST (addr! (AddrAU.f_memcpy + 0x88)) m1 x5 x6 x7 xa1 xa2 xa3 (LW w) x15 x16 x17 x28).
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
    evtF asegs RNG POST (ST (addr! (AddrAU.f_memcpy + 0x1ac)) m1 x5 x6 x7 xa1 xa2 xa3 (LW w) (Z_to_bv 64 18) x16 x17 x28).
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
    evtF asegs RNG POST (ST (addr! (AddrAU.f_memcpy + 0x198)) m1 x5 x6 x7 xa1 xa2 xa3 (LW w) x15 x16 x17 x28).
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
    evtF asegs RNG POST (ST (addr! (AddrAU.f_memcpy + 0x240)) m1 x5 x6 x7 xa1 xa2 xa3 (LW w) (Z_to_bv 64 16) x16 x17 x28).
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
    evtF asegs RNG POST (ST (addr! (AddrAU.f_memcpy + 0x21c)) m1 x5 x6 x7 xa1 xa2 xa3 (LW w) x15 x16 x17 x28).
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
    evtF asegs RNG POST (ST (addr! (AddrAU.f_memcpy + 0x74)) m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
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
    evtF asegs RNG POST (ST (addr! (AddrAU.f_memcpy + 0x50)) m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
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
    evtF asegs RNG POST (ST (addr! (AddrAU.f_memcpy + 0x48)) m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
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
    evtF asegs RNG POST (ST (addr! (AddrAU.f_memcpy + 0x18)) m1 x5 x6 x7 xa1 xa2 xa3 xa4 (Z_to_bv 64 1) x16 x17 x28).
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
    evtF asegs RNG POST (ST AddrAU.f_memcpy m t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3).
  Proof using AB LEN SEP RS RD.
    ltac2:(KReplay.run1z (kr_t_F_memcpy ()) [] "#%B}p%1p%2p%3p%4p%5p%6p'2g0000S10g000PS11g0013S12g001QS13Q!s%$g0026S14O1O1S15O1S16!s2%7O1g002[g003fS18p,1mg005>S19Q12Q!sh'Q!sW':O1S1;O1S1<p,2a0O2S1=g005hS1>g006HS1?g007Rg008\S1@Q19Q!sS%2O2S1AO1S1Bf0O2g009<S1CQ1?O1O3O4g009\Q!tS%!s\,1O2S1Dp,3srcO4S1Eg00:f!sM&O2S1Fg00;oQ!tM$==S1Gg00=]S1HQ1HO2S1Ig00>;S1JQ!s9$Q!t~$>[S1KQ1=Q1AO2S1LO4Q1CQ1IO1O3S1M!t&%g00?8Q!s4%!s8$3S1Ng00@A!tM+g00AO!s4&!sI'Og00BX!u?+=Q1Bf5f4O6g00CkS1P!sA,f5!um$E2!uV%f6g00FBS1Qg00F`S1RQ1BQ1Rg00G?S1SQ1Rf0g00GYS1TQ17!v4&2S1UO3i201npB0120g00H9Q!sV$!sg$UO3!s4$Hg00HdS1Vg00IAS1W!uu&Xg00I_S1YQ1UO1S1ZO3g00J?S1[!si$H!sr%O1Q1Y!so%O1!s?$Rg00Jd!s9%Q1Yf1!sI$f0O1!t@&Rf1f0!st$KA!s1$2O3i211y!tw$1i221x!s1$2S1\!tz$Xg00Kd!sv$R!wx'@Q1Hf0!sN%!tQ$HQ1VQ1Wf0O2!sd']g00LIQ1AQ1Ag00M6S1^!sO$AO2O<S1_Q1UQ1ZQ!s<&ZO2S1`O<g00MP!vI'UQ1B!vI'!sR$XO3S1aQ!u}@\!t#'`!u6$]Q1AO1Q1_O<p,3LENO4S1bQ1ag00N7!w#&cg00N\S1dQ1W!tZ&eg00O8Q!wZ+fg00OZg00P4S1gg00POS1h!sF,i!tu'XQ1AO3O2Q1gQ1d!uw$WO2!sD-WO3O!}2$j!s5$Hg00Pkg00QSS1k!~;$!~x&lQ1kQ!~<%!|h$nQ!t?&lO2S1oQ!t}&mO2!s?%g00R1Q1l!s9$S1pO2pB1000S1q!s/'r!s['!si$sg00RNS1tg00Rj!s`%f1O3pB0000i232Ha!x>$3S1uQ1sQ1t!sf'pO2S1v!s}%pB1!sI$wf1Q1^g00SNS1xg00T4S1y!t='O2Q1oeS1zO1S1{Q1q!yd'>g00TUS1|g00UAg00Um!v4%VV!s-%W?!s-&`!v9%2g00X>S1}!s=%Xgg00YFS1~O1O2O3Q!s?$Q1~O2!{P$YeO2Q1CQ1|!{m%0!s0$g00ZQ!sg%ZoS20Q1Hf2O2f1g00[MS21!ye$!~m$[kS22!s5$g00\IS23g00\mS24!s;']XS25g00^7S26Q26g00^WS27g00_7S28Q!sQ&Q25Q!sG$Q!sB%[S29!tR%`FS2:!u,$!xn&2S2;g00`iS2<Q!sA&4O2S2=!tb$aPS2>O7g00b0S2?Q26O1Q!t79Q!t2$Q2=Q2<Q2;O4Q2>O7O8g00bR!sW,7O2S2@g00c4f0f2!x8%cfS2Ag00dFS2B!{+%!s6%ff0f2O2Q2BO3dg00e!}F%Wf1O3O4S2Ci244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!z,$7i284__x!#3S$8!y?'SQ1H!#4n$S2D!s5+2O3!zE-7!s+$8f0Q1Zf4f7O3i297__arith!t9$9i2:7__sat14!s7$:i2;!s7&3!s7$;!s='<3z12!s3$<i2=3H!s3&=i2>4cstr!s4$>i2?4LEN0!s4$?O4Q1TQ17f6!zf$f1!#9o06f5O6O6!zW$gKS2E!#9`&Q1~O3Q1QQ11Q1<O1S2Fg00hYS2Gp,2a1g00ifS2H!#>E'g00jNS2I!#35&2JO1S2KO1S2Lg00k3S2MQ2LQ1kQ!sK-Ng00kVS2OQ2LQ2NO2O3S2PO2S2QO2S2RQ2F!xS$Ff0g00lIS2SQ1<g00loS2TQ1D!s[$S2UO2S2VO3i2@1b!wm$@Q1^Q2FQ2V!y>&FQ!sb$Q!s]$g00mM!s4$!t6$W!~n$2VO3e!sR'R!s5%g00n3S2Xg00n[S2Y!us'oGS2Z!uF$<Q2PO3S2[O3S2\g0102S2]!sN$!uK$PO3O6!s|'\Q2VQ2FeO3g011AS2^!wV$3RNGg012Rp,2rap,2spp,2gpp,2tpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1p,1Fp,2fcp,2a0!te$p,2a!#?9%p,1mOGS2_g014<!tL:t0p,2t1p,2t2!t[0!sv12a3p,2a4p,2a5p,2a6p,2a7!u'Y2t3p,2t4p,2t5p,2t6OOp,1!x3'!#:8%!s%$2I!s%,!s5%!sA/!sJ,KO1!s$,S2`!s,%a!s:/b!s3+2S2c!vU$Q2?Q2FO1S2d!#F}$15CS2eQ18O1Q2M!{f$:O1S2f!{A&!tB/!s//!to/!u%5!|=%g!tU%hO1S2i!t}/!s>%j!s95kQ2OQ2fQ2k!|J%lg016QS2mQ2Y!tm&!tV&!}$&nO1S2o!tz$gO1S2p!sg$!s7%j!#:P%2M!s8'IQ2n!s^%q!sN-i!sN'PO4S2r!wT$5O1S2sg017=S2tg018DS2u!{[$!s+?g0191!w#&vg019^S2wQ2F!xa%2Q2vO4S2xQ!s;'a5!s;&!s8+t2O2S2y!s{'v!s?+s7!sf+z!sV-gpO2S2{!tY1!s\-3!t/3a1O2!sN43s11!sO&O4S2|O4S2}!sY+raO2S2~!uk7!t8,a7!t83s!t872s9!t7,30!un,0O2S31!u><!vG'S32!s;%!#5a$!sO4t4!sO+3O4O4O4Q2d!w{=!u6-6!u640!u688!u6+!tC,p!sP,!sV44!wH42!u/8!wp'!v8%!tU-pO2S35!u4As2!t44!vo$6!sQ43s10!wH-7!tO,1O2S38!t0<!z~+39!t3,4!uA8!ws,:!uF';O4!#5G62IQ!#4U+S3<O2S3=!#4X%dp,1mQ!#4K%O7Q1^g01:@S3>Q11Q2fO1S3?O1S3@Q2wQ3?Q2lO2S3A!#;h$3@g01:bS3BQ18Q2cO2Q3AO3dQ1^Q2Ag01;dS3CO2S3D!#BW&1<DS3EQ2lO1Q3C!sR&3>Q1Gg01=DS3F!#Sl$3GO1S3H!tD$GQ1JQ!s?$Q2rQ2sO4O2S3I!tR&Hg01>0S3J!s{&IO3dg01>aS3K!vS$Fg01@0S3Lg01A8S3MQ2t!wH1}Q!}0+30Q!|0+!{m'f!xU$NQ!{T%S3O!{W%3;O4S3P!w9$!vo;O2i2A1tpB012A!#=c$f0O5g01B?S3QQ1!#I8$1B[S3RQ1DQ2sO2S3!#Sa$1C;S3T!#>,'Q2_!u0S!xy%!u6%UO2S3VQ!}i/!yH+!u5<4i2B1z!u5$BQ!#?a,!tZ$!tWTQ3SO2S3WO2!vj+XO4S3Y!vm,Z!t^>Q2MQ!#;{4!#;o-!#=]4!#<;4!s%&;!{t%[!{}'\!s,%]!#;w2!s$3S3^!#</%3^O2O3S3_g01DDS3`g01E0S3a!#;T%!#;o-!s~$!#;o,W!sA-[!sA,12!#<R$3b!#@>/!u;&6!tV1cQ2OQ3bQ3c!tV%dO4S3eQ2sQ2tQ!vg&2A!{f%EbS3f!wH$W!~}'WO2S3gO3S3h!#386!v_8`!tN/!#?U/S3jO2S3k!#BL5!u=22aO1S3lO1S3mO1S3nO1S3oO1S3p!ss,qO2S3rn010!s#$20000S3s!#4d;Q!#4O'3_O2S3t!#4O&Q!#4J$3=O2Q3tO3dQ!#4:&Q3EQ3_!#45/!#3u3!vm$!#3u$u!#3u&Q3J!s^&u!#3p$FOS3v!{S$LQ!#3c$!wC%f0!~r;!#]B$S3w!wf%Q!wa'g01G^S3xO3g01HCS3y!s>$=Q2ZQ3b!s2$dO3O3Q!s?,!#Kg$sO2S3zO3!vO-101Q3sg01HhS3{Q3hQ3<Q3jQ3qQ2s!yM$d!#]Q%3jO2!s1'qO2O9O4Q3QQ3hQ2A!#7p$!#3G$|!vV'hf0O3S3}!s3$}Q!#4Q4!z;/f1Q3kQ!x:3!#3u<C4KsalpB112Cf1!tA+Q2BO3!#_R&!#\},W!#fW$Q3gO2S3~O3S40dS41Q40!#6[$Q3~!#T&%2Ag01J;S42!sZ'WO2S43!uT$44!t0$!#5@$f1!#aB$!#NC$AQ42Q43!|@%45!sN$g01JXS46Q1H!sA$H!sP+f0!sO&7!sw/0Q3Sg01K4S48!s1%LLS49!#8@$Q1bQ1aQ1cQ1eQ1fQ!#_>+1M\S4:!#8f'4;!#]T&DO2S4<!s4&!sB%=!s4&3SO2S4>!#VQ'000S4?Q1nQ1rQ1uQ1wQ!#]T%!#\@$!#\>&Q!#[x%Q!#[q'1NMS4@!#Z08!#ZG=g01O1S4A!wq'S4Bg01OTS4CQ!s<%!u#%D!#Zg%!#[<@4Dg01P;S4Eg01Pb!s9$!t%%lO2Q1<O3!#[V&7Q2@Q2C!#ZN$!#ZB$!#Z9$Q1g!#bW%!tG%FQ1d!w=$pO2O2f!#XF$9!#Y&$!#Y60D!#YM%!so%DS4G!#YC$!#Y<$!#Y4$!#Y+%3O2S4H!yI/3S!uu&I!z{&!#[K$g!yA,1!z9%J!sF&SQ1Hf2f1O3S4K!x$'LQ2D!sX,2f1O2S4M!sX$S4N!sL%Q4N!sd&3f2O3S4O!s>%g01QE!t4%f1n20!}9'1!}:$000i2E1m!za$E!#lW$S4P!tv&4L!}:$E!s+$0S4Q!{&$!#^_%S4R!}7&!u[%3S4S!#>]2!#=a&k!#=aL!#R^:!#98/nO1S4T!#9r-O!z-$U!s95V!#=@%4VO!v5$WQ2mg01QeS4X!#=;5!si$!#R+/4TO1S4Y!sI&4Y!sD+L!#=Y&L!xR$O3S4ZO4S4[!#<m%!#ARI36!#A?&4\!#E',4]!#W_9!v3%3iO1S4^O1S4_!ue+2S4`!#;eE4!zP$aO2S4b!#;h0kO2Q4a!#;h24W!#;h&S4c!#;k8!uk$O4O2S4d!#;k-!sa$4d!sa$eQ!#H[&!#;l,!#Ga$!u,;!#;m%AQ2XQ4Xp,2a0Q!#_#'4ZO3O3S4f!s>$g01RQQ2FQ4f!vS'!#w2$!uc$gO2!sL+oS4h!sq&L!sk$g01T>!#O1$1O6S4iO5Q!#Hf$2FQ!#c@$0!#a%$4jQ!#b9+!#aP,=!#b/$4kO2S4l!#8@%!#b&&4l!#b&5=Q!#au%4l!#au+4j!s5&2XQ!#ak$0Q2[O3S4mQ!#aS$0!#aS34mQ4l!#aS$!}43!yY&!v{9!}4E!#\Z2!s2+hO1S4n!|y5o!s95p!}4'p!|/%qQ!#\R'!#[r+!t#%!#\X$4rO1S4sO1S4t!}L-o!}L0!}D+1kQ!tW$!#\E'4u!}37!s+5!#[a%!wb%!#T~$yQ!#[7${Q2|O4Q2~Q!}F/!#S[9!}3,S4vO2S4w!}6GqO2S4x!#Eu14`O2Q4x!}34q!#Eu@!uh$!}0%y!}00qO1Q4y!su$!},4!v<D3N!v48S4z!v78!um;!}v+!zd$f0!|g+1HQ3R!{l$sO2S4{!s7$!#RE@!tu8V!x'M!tr<4!#R9E!yX=!y&%4{O2S4|!ycJS4}!ta>!#RAA!}G+!#;d1!}h2!#;y2!s;'4s!zl%~!}_050!s3/!}}2!s$5S52!~7&52!~7$53Q3`g01UP!}Y'!}t-!sv$!#RW8!tF$!sA&!#RO-!uU8!u1%!tZ54!#Rc%54!tZ%5O4S56!~g&!w1&!#Rc&VBS57!#N'%4|Q3gO3O1S58!#m88!s/+3l!t;'9!tH/:O2S5;!sb94^!sP/<O2S5=!#R'15>!#34E53O2S5?!#342wO2Q5?!#34253!#34@!v5$O4O2S5@!#34-!s^$5@!su$!#Q~0!v^%!#Q~B!#Q{%!vy0xO!t[$y!s6$w!#Qv+55!#Qv,4wQ!#Qk55>Q3{Q58Q4vQ5:Q5<!#Qf%55!#Oe%5:!#Qf'5<!#Qf+58!u~$!#Q\&58f0O3S5A!s3$A!#3h5!y4/f1Q5;Q!wk3!#Q\<F4Kd!#Q\%F!#Q\'58!#I?$!#Q49Q57Q!#Q2'4|O2S5Bf0O2O1S5C!#Q4=!s]%5B!#E@$1S5D!t5&6!uy$B!t/17O1S5E!#Q204{Q48!s+$9!#6v$!#Q$:Q4:!#7?'5F!#P{&=O2S5GQ!#Pp'4{!$0g&!#Kk%5HQ4Gi2G!#MD%6pB212!#MA@5I!uV24{!#C5$5JO1S5K!#LO$5Lg01V`S5MQ5L!sU'J!{K$S5!#Lk&5NQ5L!#L_'W;Q5JO1f0O4Q5NQ!#N32!sc%g01W\S5OQ4KO1!u;'PQ5OQ2DO!x='4M!t7&Q!t7'QQ5OQ4O!sY'g01X5!#Mu>!|-%!s+$2S5!$94&5P!yN$1!s+$2S5S!wh%!#Mp%5TQ5OQ!#Ms$!v2%3S5UO1g01XVp,1mfJQ1Wp!#|4/0!#|a4a4Q4|p!#|A-t3g01ZBS5VQ1E!v0$!$>6-JO4S5WQ1gQ!$'X'JQ1@Q1WO!td$X!sX$F!s+$NQ1OO2S5YO2S5ZO2S5[O2fHQ5VQ5WQ5[fD!s1$XQ5ZfCQ5VQ1FQ5YfG!s1$NQ1O!#75$Z]Q1M!{u%!{m$2!#ly&7O1!u_$1O1O2!$71$!vb'\fE!#i5$O4O4S5]!{/=;Q!#XC6p-0!s%/!wX$!#XU20Q1Hf1O2S5^!#XZ&Q23!#WI7!#Xl8g01[hS5_!sB7f3O6!s]:Q!sX:4!sXT5!sXT6!sX=!#Z<@BQ4EQ2=O!#Yz$S5`!t0;7O6O7!s$'S5aQ!$7Z&!tE]4B!tE+bQ5`O7O8!#[I:!yV$7i2H4__p!}H%Hi2I4__p!#:d$Ii2J4__p!#63$Ji2K4__p!#DM$Ki2L4__p5!s4$L!yZ7gf1Q1gf2Q1gf3Q1gf4!$A4&W!~}$5O2!s$'!s?+!#5F%c!sM&!z0$d!#6X,!$7r&H!s+$I!s+$J!s+$K!s+$Lf0Q1hQ1A!$?s$5e!so$L!s4&fQ5G!s7$KQ1DQ1AO2!s?&gQ4<Q1Ap,2ABO7!v=$!#^:5S5!$8{$DS5i!#7o:!#;%%1D!#9x&Fp,2a1Q3U!#9r&g01\LS5j!#GS+1D!#T<$1g01\hS5k!s3$O1O4!tx'!v3$lg01^@S5mQ1DO1O6S5n!t<'A!t<02!t<-Q!t70A!t7%2Q!t2%2!$@Z$1^aS5o!$Ek&S5pg01_>Q1A!t4%q!t4'=!t400!t4<=!#V[%!t4&0!u@$4gQ5mQ1=!sz%rO!zO%Fi2M1H!s1$M!s7%!s+4M!t1$F!#?6+3C!#?6>C!sF$!#>t9D!sc&!#>d4E!s]/0Q4{Q!#<|-K!#;<%sQ5MQ5s!#<d+!#=$$t!#;S&tQ5s!#;N'__!#<d,tQ4PQ4QQ5TQ5Ug01`A!#:V`Q!#86=5FQ5HQ!zb&!#?Y;Q5nQ5qQ!wQ,!wLGn0112@01!#En$f0O1!sJ-@ODQ4kg01amS5u!xZ&ODi2N3sfE!sI$NOD!s-$C!t;-C!s81012C!w#&3h!x[A44!x[>45!x[/!#nO/7!x[13SQ!#ht-I!s^%5RQ5SQ4RQ5OQ4SO1!#fJ:r!#},[!#QU:!s;&;!#MD+vO1!s$AS5w!#Q7&w!#O[$xQ3`Q!#|f'1kQ2KO1!#Pw,v!#Q:;1:!sA%S5y!#Q=+4~O1S5z!#Ph&z!sG%{O4S5|!#|M5!#Le$!#4;%gO3S5}!#|?8!s%%3m!uE3~O2S60!sZ6!#{X,61O2S62!#PS163!#PSFxO2S64!#{X2rO2Q64!#PS3x!#PSA|!#PS&65!#PS/xO1Q65!#PS%!#zx0!v9&x!#zW+r!#Ox,{!#zp-r!#Ox663Q3{Q5}Q3qQ5~Q61!#Ox&{!#Om&~!#Ox'61!#Ox,!#z@$!#Ox'}f0O3S66Q2AQ66!#zVD60Q!w83!#Ox<O2K!#=K$O!#Ov+}!#Ov@42Q1!#|J$67!#yt@!#:M&6!#Pp&PQ4Qf0!s>%f1O3S6!$_E$!#;f$WO3S6:!}{:6!u;8Q4WQ!#n|'!#n>>!#XS-O2S6;!z@:!#mu160!#mu'4cQ!#l~>!sx;!#b-+!#lc$Q!#kr%g01c;p,1mfG!#9WHp!$JL3t3Q!#M+8GO4S6<!#M+/G!#M+,6=Q5ZO2S6>O2fEQ5VQ6<Q6>fA!s1$=Q5Zf@!#Ln+D!#Ln+5\fB!#L6+!#:{<!#Bb$!#:o@!#9\%O!#9\,O!#9V,O!zK,!#9V?67!#9V=68!#8v-69Q5OQ6:!#8v;62!#n4U!#8s:!s8%!#x@$S6?!#6;0O1S6@!s95A!#8o%6AO2O3S6BQ2mQ!#xB'!{8%4rO1!#8t-!sn$!#8t+!$KE-!tD$!#xI,kQ14!sa&!s4+!t7%CO4S6D!#nF/!$:<$!s2&4Q!$DT'37Q!$CP'!$C5&!#tl,D!t#,S6EO2S6FO2Q!$C3'6!zY$H!}^:2IQ3oO1S6IO!}a-J!#8{E6BO2S6K!#8{162O2Q6K!#8{26B!#8{@!v$$!#8{$L!#8{-!s^$6L!#n^>!vTJ3N!v1+!#lY%!u\;!#yE41!#yE+6CO3S6MO3Q6FQ!#xp$1Q2L!s>$!#x_,g01dgS6NQ3xQ2H!sG&2S6OO2Q!#xj3!x,-P!#xd&S6!#yQ&3g!sX+Q6Nf0Q!sk$!sP,!#yx&!x~+W!sH$O2Q6Q!#yR%6PO2!sG,3~!sG&S6Rg01f4!sY+!#x|&6R!t-$!#yg&6NQ3g!tE,eQ3xg01gKO6!vA%Q3xQ6MO3S6SQ4h!ui$!v/&!sw+SQ6P!#yu8!zX&!wS9!#yuG!$B/%6!$'p46U!~<'U!}'%V!~<0!#n<-!sd$2O3Q5yQ!}R%W!#xrP!w&%!#ud66XQ2~Q3X!#r8$!}E%Yp!#xx8!}=1Z!}=GVO2S6[!}=3JO2Q6[!}=4V!}=BW!}=+\!}=0VO1Q6\!#xuD!#xH$!ub/!xL%Z!|yB!y7$!#xH&!y83Y!sj>!#?t/!tX/!w<%!#vN&!tX+!#@872IQ3!$$802S6]!#@=IZ!#@=C!te5!$O?&!v?,]!#@YShVQ1Bp,1mfH!#@\4Q6F!#@_5!#f`0jBS6!$@t$RQ1@Q1@Q5pQ1A!#GE%1R!#Tm%1@O2!#?^;!$>&5!#dV4!#dL-!$=d@j_Q!$q5$4BO3Q2<!#af+!#`=@!#@'%1HQ5o!$AM%f0O3!#^Y$f0Q1A!#TA%!#]V5!#Ao:O8!#Cq9HO4S6_!#Cq/H!#Cq-`!#Cq%aO2fFQ5VQ6_Q6afB!s1$`Q5Z!#C|$!#Cq$E!#Cq/C!#CqE!#h~3g01kB!$C@&!#m%+2s!#IU%b!#nf$1!#_f$Kg01kcQ2sg01l@!$Cw'6cO2Q3SO!$s%'g01l]!s|+4FQ1gQ4>Q1hQ3S!s:$O2S6d!sR+mD!sR+1h!tJ&!#cG$!s4$3SO2Q1d!$@8&!#cB&g01mk!s_+6b!tv&6c!u1$!sJ+nQ!sJ53SQ1D!sJ'!{x%o7!uE,eeQ6ef4!{3$xQ!$|I$!u+%Q4FeO1Q6df1Q1tQ1sf9f0f1O2i2P1!$}Z$PQ1sQ1v!yU$Pf:Q1zO1!#m%H!#lwCg020H!#i=T!$z0$!#i='O6!#j3'!#n-9!#jUD5b!#jXDC!}7,O7O8!#jTB!s+$H!s+$I!s+$J!s+$K!s+$!#j+7SQ1H!}g%3g020l!#3z&!#j?2f5Q1gQ5df6!#j=05c!$H>$f2!yk,!#j5O5eQ!#iw$!#id&fC!#if$8!#364i2Q2z!#N#$Qi2R2H!$IF$R!tW'iO2ei2S2H!v9%Si2T2H!${n$Ti2U2H!${Z$Ui2V2H!#4>$V!sh%!s+$!#NP$!#4D-!#Nn$!#O;>Q!#7h$!#D-&O1S6fQ6fQ6EQ1KQ5l!#E2+!#7}%2F!w%&6f!#7}~!#7}/21IS6g!#8$&!#k\$!#Fq+h!#88$!sG%!sM,BO3Q6h!$N2'!#8NJ1Kf0!uk/K!s8&WO2!#N>-!#8h+D!#8hVOEOD!#ST%N!#S\B!#gC9!sJ%@!#fxH!sj:C!sj'Q2UQ5u!#oh%!tg'i2W2CP!s2$Wi2X3DST!s3$Xi2Y2W!t:%Yi2Z2MU!s2$Zi2[2M!}o%[i2\3SRC!s3$\i2]4DST!#|J$]i2^4junk!s4$^o").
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
        F (Z_to_bv 64 AddrAU.f_memcpy) fc None m (seg_rom asegs)).
Proof.
  intros until junk. intros SRC LEN DST SEP MI RS RD.
  eapply memcpy_body; try eassumption.
  pose proof (rw_cells_bound _ _ _ _ DST) as B. cbn [cells_size csize Nat.add] in B.
  pose proof (bytes_at_bound _ _ _ _ SRC) as B2.
  pose proof (bv_unsigned_in_range 64 a2) as R. unfold bv_modulus in R. cbn in R. cbn. lia.
Qed.
End CANSEC1.
