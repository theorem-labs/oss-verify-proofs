(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflG1DiA1.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), G1 (              ,           ): DICTID, part 1: the walks (                 ). The NEEDBITS(32)
   byte loop is TIME's (InflGzTmA1) at other offsets, with a6 := &strm->adler (frame 360) loaded before it.
   - idi_skip: the arm (+0xa18), bits > 31: a6 := ZP + 96 (+0xe68), on to +0xe6c;
   - idi_head: bits <= 31: a1 = a3 = next, a4 = bits, a6 := ZP + 96, to the loop's head (+0xa30);
   - idi_dry: have = 0 at the head: to OS's leave entry +0x4998 (InflGzOsA1.ios_V);
   - idi_step_h / idi_step_e: one byte, back to the head (old bits <= 23) or on to +0xe6c (old bits >= 24);
   - idi_tail: +0xe6c, state->check := ZSWAP32(hold) (frame 416), strm->adler := it (a6), hold := 0, bits := 0,
     mode := DICT (frame 488 - 19), into DICT's code (+0xef4). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflArmLib6b.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzOsA1.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_InflG1DiA1 () := KReplay.lz_vm "#$@HC;9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr27LayoutA8amem_rngK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3C<!uTa3J6A;InflA_Tab1aBia_shadow_of_rangeC56Stdlib6ZArith6BinInt1Z3add!sC<>pow_pos_nonneg!sN<2lt!vo@1!s`>!ti>powI!s}+4Init5Logic4True00!s_<:pow!u%'4!sJ&9micromega9SatDivModCZ_mod!sP&!uZC6modulo!swCdiv!swJ3divI!vT?0K!us19Datatypes4list01I!tZ5:ZM!s1';!t>%!yf$00I!srA0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!tg8!sp22K!v>A!t[F7!~'>N!t/>6option02!uCI3!tXE3!xz<8B!v|&!sH6!{k-CZ!sT$Checker_soundK!#3Z62eq01!yq=bool!}G?!sF$1I!t$;0!ttA=!tt0!sR6!|{&4f!{f5!t3%3and00!#;mcShadowA3SHB!srk9!#:$'C!u/76eq_ind!#;IcD6A9!t@%Sym=!#;D+divK!vO<!#:6<7div_pos!~gF3!#69?!t1=Bdiv_lt_upper_b!zX%!t<D6!|CE5!zE9or!#;y=3mul!vF,5Lists7ListDef6Forall02I9!wkT2E16SymEx28sideco!ze$!snac_denot!yIg6Segs6a8s6a_segs!thY9!th%Tac3mkEC!#3':3app!#=iA2!tOc6NoVal!u>d2F0!v%dF0'K!yGi5!snY:!sn%Expr4e!#;a@3nat!sEC1!tTj:!snj1!v|j1K4ELinuxProcessSemantics5Riscv5Instr;branch_!sX&!tHi3!sn`6region01!#3UYMemRel<cell_read_at!#:@78!#:@$_r!#@dH!#8?<6of_nat!sF<9mod_small!#>@5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!vE9!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!~6@0!#C<9x00I45stdpp9bitvector;definitions2bv!#Mn=!#G3&0C8!z]T8PropExec3rdnC!#35b2zw!sjeed!#ImC1C!#3O9?!s<26BvBase=bytes_le_to_Z!#D0p6sh0_r!#B/6!#S$:!#K{D5Psatz!#B`7!sO82!tLN1!#Ds?3!#E~<add_0_r!#CBB1!#BR_9scs!#BS%!#>Ta=!t^%_o!#4k$!|%^4getrK!}WD1!#It7!#\0$!#=hj3!v4c7pins_ok!#Q6<prod00I!t~i!#Q~=!t6$1!#35dvv!v2c8vb_go!#FJe8f!soj7rg!so$I!#@Df!#VJB2!}g`7flat_ok!#KR<snd!t0`6sok!t/@fst!#8^J>Riscv!sE+8store_ok!#B$<to!#B$?3sub!x\c>symex_!tZ'!#>c2Peano2l!#hU54Znat5Nat2Z6inj_leC!#4T?;bv_unsigned!#@]A7!#D#%!{yd!{0&!{yW4LibA5ExecF6acc_in!ska<rng_acc_litZ!#Z-@mod!#EQ73no!xz==mod_pos!#YX$!sMAneg!sM25!#EM$PreOmega1Z;div_0_r_ext!sL>mod!sL'!#>DM3!#?AJ4!#[L=3Pol!#t#>1Z!t6M5!sOK7!#]QE7!#H775False!#[[Z7!{:%F7accs_ok!sla8run_accsC=!{9U!#w82:InflG1DiA13FXG6idiD_C!}qc4RVal!skc;entry_state!#7h;6length!vpa<symexF!#k?$!#`@m7s6a_rom!#V@_9sym!u{%!#D9k;!snj7!snj9!snj6!#A'`s!z/$00K!slg1I!xcj!#hW`3runC!#^y?7Prelude5bvmap!#CW`reg!#56\!v_+_r!#i[e6reg!#>5X!#Gu0changed!sndsr_pins!v9`5sr_i!#G8ainv_ok!z[V!#AD,7mstepsF!#[}`4mkst!uC`4s_pc!sh`9mem!#V2^!w_+_log!v'V7CatExec6wbytes!#]2RZ_to_le_!sc%:!wRUZlibSpec6zmodel<InflateState7ZSWAP32!#L/<lor!sC<4la!#~D-!$'%50!#K8@5bv_eq!sJA4BvWf!unV!#=G$J6U!ug$ArmLib6b:zswap_exec!$&\9x01!#kD;tra!~=b6sr_get!#C]u5idi_E!t#{D".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                LiaTuning cleanup pass off in this file *)

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac rg HR r tac := let A := fresh "A" in symex_reg HR r as A; rewrite A; tac.
Local Ltac sh1 := match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                    replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep.

Definition idi_A : Z := (addr! (AddrA.f_inflate + 0x9fc)).
Definition idi_H : Z := (addr! (AddrA.f_inflate + 0xa14)).
Definition idi_E : Z := (addr! (AddrA.f_inflate + 0xe4c)).
Definition idi_D : Z := (addr! (AddrA.f_inflate + 0xed4)).
Definition idiE_C : cfg := CFG [] [] [] [idi_E] [].
Definition idiH_C : cfg := CFG [] [] [] [idi_H] [].
Definition idiD_C : cfg := CFG [] [] [] [idi_D] [].

(** +0xa18: bits > 31, a6 := &strm->adler, on to +0xe6c *)
Lemma idi_skip : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA ZP bits : Z),
  getr R 19 = zw bits -> getr R 9 = zw FA -> 32 <= bits < 64 -> 0 < FA < 2 ^ 59 -> FA mod 32 = 0 ->
  0 < ZP < 2 ^ 47 -> cell s6a_segs M (FA + 344) 8 (ZP + 96) -> rng RNG FA 640 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw idi_A) M s6a_rom) (mkst R' (zw idi_E) M s6a_rom)
    /\ getr R' 16 = zw (ZP + 96) /\ (forall q, reg_in q [11; 16]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA ZP bits H19 H9 Hb HFA HFAa HZ C360 FpF. unfold idi_A, idi_E.
  symexF s6a_segs idiE_C 11%nat [true] [RVal (EVar 34%nat)] [(19, EVar 32%nat); (9, EVar 33%nat)]
    [(32%nat, 64); (33%nat, 2^59); (34%nat, 2^48)]
    NoRegions [bits; FA; ZP + 96] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflate + 0x9fc))) M s6a_rom) R' HR Hfr Hms.
  all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DISK" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-DISK" T end; fail]|].
  split; [rg HR (16%bv : reg) ltac:(reflexivity)|].
  fr_done Hfr.
Qed.

(** +0xa18: bits <= 31, to the loop's head with a1 = a3 = next, a4 = bits, a6 := &strm->adler *)
Lemma idi_head : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA ZP bits x : Z),
  getr R 19 = zw bits -> getr R 26 = zw x -> getr R 9 = zw FA -> 0 <= bits <= 31 -> 0 <= x < 2 ^ 64 ->
  0 < FA < 2 ^ 59 -> FA mod 32 = 0 -> 0 < ZP < 2 ^ 47 -> cell s6a_segs M (FA + 344) 8 (ZP + 96) -> rng RNG FA 640 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw idi_A) M s6a_rom) (mkst R' (zw idi_H) M s6a_rom)
    /\ getr R' 11 = zw x /\ getr R' 13 = zw x /\ getr R' 14 = zw bits /\ getr R' 16 = zw (ZP + 96)
    /\ (forall q, reg_in q [11; 13; 14; 16]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA ZP bits x H19 H21 H9 Hb Hx HFA HFAa HZ C360 FpF. unfold idi_A, idi_H.
  symexF s6a_segs idiH_C 14%nat [false] [RVal (EVar 35%nat)] [(19, EVar 32%nat); (26, EVar 33%nat); (9, EVar 34%nat)]
    [(32%nat, 32); (33%nat, 2^64); (34%nat, 2^59); (35%nat, 2^48)]
    NoRegions [bits; x; FA; ZP + 96] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflate + 0x9fc))) M s6a_rom) R' HR Hfr Hms.
  all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DIHD" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-DIHD" T end; fail]|].
  split; [rg HR (11%bv : reg) ltac:(reflexivity)|].
  split; [rg HR (13%bv : reg) ltac:(reflexivity)|].
  split; [rg HR (14%bv : reg) ltac:(reflexivity)|].
  split; [rg HR (16%bv : reg) ltac:(reflexivity)|].
  fr_done Hfr.
Qed.

(** have = 0 at the head: to the leave entry (+0x4998) *)
Lemma idi_dry : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word),
  getr R 27 = zw 0 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw idi_H) M s6a_rom) (mkst R' (zw ios_V) M s6a_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros RNG M R H24. unfold idi_H, ios_V.
  symexF s6a_segs iosV_C 10%nat [false] (@nil (option expr)) [(27, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflate + 0xa14))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DIDRY" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  intros q. apply Hfr. reflexivity.
Qed.

(** a trip: next x lies in an input range [P, P + L) with shz shadow; from the head (have <> 0) *)
Section Trip.
  Variables (M : word -> option byte) (R : bvmap 5 word) (x hold bits have b P L : Z).
  Hypothesis H11 : getr R 11 = zw x.
  Hypothesis H13 : getr R 13 = zw x.
  Hypothesis H14 : getr R 14 = zw bits.
  Hypothesis H21 : getr R 26 = zw x.
  Hypothesis H19 : getr R 19 = zw bits.
  Hypothesis H24 : getr R 27 = zw have.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis Hh : 0 <= hold < 2 ^ bits.
  Hypothesis Hb : 0 <= bits <= 31.
  Hypothesis Hhv : 0 < have < 2 ^ 31.
  Hypothesis Hbb : 0 <= b < 256.
  Hypothesis HP : 0 <= P.
  Hypothesis HL : 0 < L.
  Hypothesis HPL : P + L <= 2 ^ 47.
  Hypothesis Hx : P <= x < P + L.
  Hypothesis AmP : LayoutA.amem_rng P L.
  Hypothesis Zp : shz s6a_segs M P L.
  Hypothesis Cb : cell s6a_segs M x 1 b.
  Variable RNG : footprint.
  Hypothesis FpP : rng RNG P L.
  Hypothesis FpPs : rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).

  Local Ltac pre :=
    unfold SHB in H25;
    pose proof (ia_shadow_of_range x ltac:(lia)) as Rx; rewrite shadow_of_div in Rx; unfold SHB in Rx;
    pose proof (Z.pow_pos_nonneg 2 bits ltac:(lia)) as P0;
    pose proof (Z.pow_le_mono_r 2 bits 31 ltac:(lia) ltac:(lia)) as P31.

  Local Ltac post HR Hfr :=
    split; [rg HR (20%bv : reg) ltac:(first [f_equal; rewrite ?zalu_sll_small by nia; lia
                                             | match goal with |- ?G => idtac "G26" G end; fail])|];
    split; [rg HR (19%bv : reg) ltac:(f_equal; rewrite ?szwrap32_small by lia; lia)|];
    split; [rg HR (14%bv : reg) ltac:(f_equal; lia)|];
    split; [rg HR (27%bv : reg) ltac:(f_equal; rewrite ?szwrap32_small by lia; lia)|];
    split; [rg HR (26%bv : reg) ltac:(f_equal; lia)|];
    split; [rg HR (11%bv : reg) ltac:(f_equal; lia)|];
    split; [rg HR (13%bv : reg) ltac:(f_equal; lia)| fr_done Hfr].

  (** old bits <= 23: back to the head *)
  Lemma idi_step_h : bits <= 23 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw idi_H) M s6a_rom) (mkst R' (zw idi_H) M s6a_rom)
      /\ getr R' 20 = zw (hold + b * 2 ^ bits) /\ getr R' 19 = zw (bits + 8) /\ getr R' 14 = zw (bits + 8)
      /\ getr R' 27 = zw (have - 1) /\ getr R' 26 = zw (x + 1) /\ getr R' 11 = zw (x + 1) /\ getr R' 13 = zw (x + 1)
      /\ (forall q, reg_in q [11; 12; 13; 14; 15; 19; 26; 27; 20]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hb23. pre. unfold idi_H.
    pose proof (Z.pow_le_mono_r 2 bits 23 ltac:(lia) ltac:(lia)) as P23.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF s6a_segs idiH_C 30%nat [true; false; true] [RVal (ELit 0); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (13, EVar 32%nat); (14, EVar 34%nat); (26, EVar 32%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^23); (34%nat, 24); (35%nat, 2^31); (36%nat, 256)]
        NoRegions [x; hold; bits; have; b] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0xa14))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DISTH0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-DIH0" T end; fail]|].
      post HR Hfr.
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF s6a_segs idiH_C 30%nat [true; true; true; true] [RVal (EVar 37%nat); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (13, EVar 32%nat); (14, EVar 34%nat); (26, EVar 32%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^23); (34%nat, 24); (35%nat, 2^31); (36%nat, 256); (37%nat, 8)]
        NoRegions [x; hold; bits; have; b; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0xa14))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DISTH1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-DIH1" T end; fail]|].
      post HR Hfr.
  Qed.

  (** old bits >= 24: on past the loop to +0xe6c *)
  Lemma idi_step_e : 24 <= bits ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw idi_H) M s6a_rom) (mkst R' (zw idi_E) M s6a_rom)
      /\ getr R' 20 = zw (hold + b * 2 ^ bits) /\ getr R' 19 = zw (bits + 8) /\ getr R' 14 = zw (bits + 8)
      /\ getr R' 27 = zw (have - 1) /\ getr R' 26 = zw (x + 1) /\ getr R' 11 = zw (x + 1) /\ getr R' 13 = zw (x + 1)
      /\ (forall q, reg_in q [11; 12; 13; 14; 15; 19; 26; 27; 20]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hb24. pre. unfold idi_H, idi_E.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF s6a_segs idiE_C 30%nat [true; false; false] [RVal (ELit 0); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (13, EVar 32%nat); (14, EVar 34%nat); (26, EVar 32%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^31); (34%nat, 32); (35%nat, 2^31); (36%nat, 256)]
        NoRegions [x; hold; bits; have; b] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0xa14))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DISTE0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-DIE0" T end; fail]|].
      post HR Hfr.
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF s6a_segs idiE_C 30%nat [true; true; true; false] [RVal (EVar 37%nat); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (13, EVar 32%nat); (14, EVar 34%nat); (26, EVar 32%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^31); (34%nat, 32); (35%nat, 2^31); (36%nat, 256); (37%nat, 8)]
        NoRegions [x; hold; bits; have; b; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0xa14))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DISTE1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-DIE1" T end; fail]|].
      post HR Hfr.
  Qed.
End Trip.

(** +0xe6c: check := ZSWAP32(hold), strm->adler := it, INITBITS, mode := DICT, into DICT's code *)
Section Tail.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ZP hold : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H16 : getr R 16 = zw (ZP + 96).
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H22 : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis H7 : getr R 1 = zw (S + 8).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis HZa : ZP mod 8 = 0.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 640 <= ZP.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis Zz : shz0 s6a_segs M ZP 112.
  Hypothesis C416 : cell s6a_segs M (FA + 392) 8 (S + 40).
  Hypothesis C488 : cell s6a_segs M (FA + 472) 8 16209.
  Hypothesis WS : forall y : word, S <= bv_unsigned y < S + 7176 -> M y <> None.
  Hypothesis WZ : forall y : word, ZP + 96 <= bv_unsigned y < ZP + 104 -> M y <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpZ : rng RNG ZP 112.
  Hypothesis FpZs : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Local Ltac pre :=
    unfold SHB in H25; pose proof AmS as AmS'; pose proof AmZ as AmZ';
    pose proof (ia_shadow_of_range (ZP + 96) ltac:(lia)) as R96;
    pose proof (ia_shadow_of_range (S + 8) ltac:(lia)) as R8;
    pose proof (ia_shadow_of_range (S + 40) ltac:(lia)) as R32;
    rewrite shadow_of_div in R96, R8, R32; unfold SHB in R96, R8, R32;
    pose proof AmS as AmS2; unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmS2;
    pose proof AmZ as AmZ2; unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmZ2;
    pose proof AmF as AmF2; unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmF2;
    assert (D96 : 0 <= (ZP + 96) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (D8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (D32 : 0 <= (S + 40) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).

  Lemma idi_tail :
    exists R', mstepsF s6a_segs RNG (mkst R (zw idi_E) M s6a_rom)
                 (mkst R' (zw idi_D) (wbytes (wbytes (wbytes M (zw (S + 40)) (Z_to_le_bytes 8 (ZSWAP32 hold)))
                                                     (zw (ZP + 96)) (Z_to_le_bytes 8 (ZSWAP32 hold)))
                                             (zw (S + 8)) (Z_to_le_bytes 4 16190)) s6a_rom)
      /\ getr R' 20 = zw 0 /\ getr R' 19 = zw 0
      /\ (forall q, reg_in q [10; 11; 12; 13; 19; 20]%bv = false -> getr R' q = getr R q).
  Proof using All.
    ltac2:(KReplay.run1z (kr_t_InflG1DiA1 ()) [] "#1#Wp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3p,3AmSg0000S10p,1Sg001AS11g001_S12Q!s%$g002DS13Q!s7'!s%-3Q13g002iS14O1O1S15O1S16O1S17!s7%8O1!s/%9!s/%O1S1:O2S1;!tO$ZQ10p,2ZPQ11Q18O1S1<O2S1=g003NS1>g0051S1?!sK,!tR5!tJ&@O1S1AO1S1BO1S1C!s<%DO2S1Eg005NS1F!sh'!sY&G!s6$!si,HO2S1Ig0066S1Jg006RS1KQ1GO2S1Lg0070S1MQ1KQ1HO2Q1JQ1Kg007LS1NQ1G!s<$S1OO2S1PpB1000!s+%S1QQ!s^&!sq$Rg007iS!w:$8ES1T!sc%f1O3pB0000i202HapB0120S1UQ1RQ1S!si'!t-$V!t-+!sI$Wg008iS1Xp,2FA!vG7!uY&YO1S1ZO1S1[O1S1\O1S1]O2S1^!t,%!sf$O2S1_!t=']O2!s1%g009ZS1`!t1&!s\$aO2S1b!ub1cQ1FQ!vz&!y<&Q!y0%dO1S1eO1S1fO1S1gO2S1hQ1L!t9'g!vs'Q!vn&!sH$iO2!t/1j!v-'!vV%g!vV,!vP'k!vP1!sh/!sF$lg00::S1mp,1S!vp&n!uw'1SO2S1oQ1V!un+:kS1p!sR-q!ta3r!uj-3!s%-!w?,sO1S1t!s2%uO1S1vO2S1w!ut-v!ut3!sH$x!t93y!ut1v!ut5z!ut1x!ut3{!t{46!tf%|O1S1}O2S1~!tf-}!tf3}O2S20!tf221!tf1}!tf422!tf0!sh0!sF$3Q1X!w'%1Q!z]$24O2S25Q1o!sZ'4!zK'Q1`!sQ$!sI%6O2S27!t^18!zE1\O1S29O1S2:O2S2;!uW,2:!uW2!sH%<!uW3=!uW02:!uW5>!uW1<!uW3?!uW$!#4x&ZO1S2@O2S2A!}2+ZPO2S2B!sh'!sD$C!uh-2ZP!s<&DO2S2E!tp1FQ1m!t-&OO2S2GQ2B!{,+Q1p!sB/H!uU3IQ1mQ1?!vt%!t1$J!sQ&K!t]'JO2S2L!sx/Q!sK+MO2S2N!sy1Og00;HS2Pg00;fS2Qg00<FS2RO1g00=2S2SQ!s3'RS2TQ2Pf1O2S2Ug00>0S2VQ2P!sE$>NS2Wg00?2S2X!s;'?]S2Yg00@<S2ZQ2Zg00@\S2[g00A<S2\Q!sQ&Q2YQ!sG$Q!sB%`S2]!sB:BDS2^Q!u#$BoS2_Q2PQ1KO2S2`g00CRS2ag00D9S2b!sA$!z<$cO4g00D\S2dO7S2eQ!t,9Q!t$$Q2cQ!sk$E<S2f!s7$!t4%GO2S2gg00E_S2hQ1uO1O3S2iO4Q!s~%jO7S2kg00F=S2lQ2ZO1Q!u[9!tOB`g00F_S2mg00GFS2n!te'!tW%!yp$oO3S2p!tJ+q!syBpQ2aQ!uE&gQ2hQ1f!u5%r!si&O7O8g00Gi!sl,[O2S2sg00HKf0f2g00I=S2tg00IWS2ug00J7S2vO2S2wg00JWS2xQ!s>$K1f0f2O2Q2vO3dg00K]!wo%f1O3O4S2yi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!~#$4!xn%L<S2z!~v%f0O2S2{Q1Jf0Q1xO2S2|O2S2}Q2z!{q'?f1!vY&~O2S30Q1JQ2~Q1iO2!~e04f!#A$$p,2HZO2S31i257__arith!t\$5i268__sat489!s8$6i27!s8&90!s8$7i28!s8'1!s8$8i29!s8'2!s8$9i2:!s8'3!s8$:i2;!s8'4!s8$;i2<!s8'5!s8$<i2=!s8'6!s8$=i2>!s8'7!s8$>i2?!s8'8!s8$?i2@!s8'!u&%@i2A!s8%50!u&%Ai2B!s8'!u&%Bi2C!s8'!u&%Ci2D!s8'!u&%Di2E!s8'!u&%EO2!w>%g00LWS32g00McS33Q1EO1S34!#7u$34!#:N&!#AC'dO1S35O1S36O1S37O2S38O2O2Q1>Q2J!#9#%!s>%9!#8o+37!#8o'38!#6513:!#8d/37!#8d33;!#8d/!sh0!sF$<Q1IQ1QQ1UQ1WQ1^Q1cQ1hQ1jQ1kQ1lQ1nQ1rQ1wQ1yQ1zQ1{Q1~Q21Q22Q23Q25Q28Q2;Q2=Q2>Q2?Q2AQ2FQ2GQ2IQ2KQ2O!}L$QQ2RO1Q!#6p%Q2UQ!#6\%Q2W!~89kQ!#3l`Q2mQ!#3b12@O2S3=O3S3>!#3b&3?!soA3>Q2aQ!#3O/Q2sQ2y!x{$!y_%!yS%3!}u+Q!}Q4!tH%!s'$A!y4$@!}Q:1Sp,2HSO2S3B!s|$!{}%!{q%!{e%!{Y%!{M%:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$!sz%C!s+$D!s+$Ei2F!{G'!t:%Fi2G!s8'!tF%G!{Y'Q32Q33Q2JO1S3C!{O&CQ!{+,!#=W%!#Iw/sO1S3DO1S3!|-$FO1S3GO2S3HQ39Q3:Q3;Q!zD~!zD~!zDY!us%IO3S3J!zD+K!zDBJ!zDg!tH%LO2S3M!x%$L!zD6Q!z7~!z70!s+$F!s+$!yw33HO1S3N!yw&N!yw&g00O5S3!x9$3!uX%!sZ&f0!sQ$f0!sP&i2H1z!v#$HS3Pf2Q1?Q1pQ1E!#D\$3Q!#QY6!s%A3!s%CeO1S3RO1O1S3S!#Vm&!s$GS3T!s,%UO2S3Vg00OQS3WQ1EO1O6!v6-V!v-&V!u\$S3XO2Q!v+&CQ!u]'2MQ!so%YQ3W!}`$!sj0Y!sj&Y!sj&Z!sj,NQ!vI-3H!vI&[!su&\Q3W!w^$!su0\!su&\!su&]O2!#Zy$Q!#YY+=!s/$F!#Yb$!#Ut43F!v%/^!xU$PmS3!#UX&3QO2S3`!t5$Q!#<B3!#R1$3aO1S3bO2S3cO2S3dg00QHS3e!xa%Q1m!uG,f!s~'HO2S3g!#Jm+3[O2S3h!#<N0i!#4F/!#4^/!#4R$!#4Fc1m!zV,j!}d'EO2S3kQ1VQ3`!t_1lp-0!#4zY!#4o9eg00QiS3m!sE7f3O6S3nO7S3o!#5a+q!#4,Bi2I4__p!#FP$I!u%'zQ2{f1O2S3pQ30!#3{-!s+$If0Q1J!#P4%xO2S3q!#F&,3S3r!t1$!#4GkS3s!s/$!#4JAQ3fQ!xv~!xv'3jQ3l!xE3g00RMS3t!w^&!xO'!#9jB!#L{1!#bA&O3S3u!#9i'v!x1;Q1Pf!#GZ$5S3w!s/$!w4hx!s/$!w4BS3yO4g00RkS3z!}u&3cQ3y!wMI!#Gi$!~h${!#Gi,b!#Gi+c!#Gi2|!#Gi0b!#Gi4}!#Gi0c!#Gi2~!xg1!xy%!xmWp-0!~=[g00SWS40!~YO3n!yaB!#TI1<O2S41O3S42Q2m!#@]&UO2S43!#@$'!t;<!#3f84O6S44!tVA!t=&i!#A4+7!#4:+!#UoCg00T;S45!t{$u!|$03a!{{$46O3S47!t,'!#52A!#5&$i2J4__p2!s4$J!x#+g00T^S48Q2zf1!yG$?f0!vX&9!vJ$O2Q2zf2Q1MQ49Q1xO2!#Gc$JQ2~g00U8S4:!{[%O2S4;!#B{0!#5~$!s+$Jf0!t-$!#@Ws!s%2!sk729!#@Q14<O1!s$aS4=!#b_%Q2B!s0$fFO!#Sx$!#E`~!#E`3i2K!#Lk&!t:%Ki2L!s8'!tF%LO5O4Q2zQ3`Q3dO2Q3_Q2N!x0$M!w}&>Q3e!#b{$!#4eG3{Q3|Q3}Q3~!#9@_!#9:%KQ2O!#>e[!#=~,3?!{rI!t:&3pQ3A!#=l;1S!#=k$4?!#RD+3S4!wa%5S4!wd%!xT~!xT/!s+$K!s+$L!wh~!wh@Q!#<Jl!s+$!uiNS4BO4Q3z!za'cQ4B!u}U!#;:]!zg1!zj\!#;5~Q1:O2S4CO3S4DQ2mQ!#;&E!#:gCD!#:g3S4E!#:jH!#\w$!#:DQ!#:<1Q!#:73!uZ$F!#:73F!#:7'S4G!#]G%!#:&D4=!#z]%4HQ1op,1SfH!#7j~!#7j:!s+$!{Q&!#7R&2NQ4>!#7R$3h!uH$[!#7R%IQ3e!#P,$!~h~!~h5!#C}0!#7RdK!#7RSM!x<5Q!#76&!s+$!#4H~!#4H;J!wLT!#JwH!t41K!#5V$!xe&cQ4K!#5V~!#5V3!#IjhQ!#3BKJ!#3Bf!~g%L!~gC!~[,I!~[~!~[P3hQ4IO2g00UUS4Lg00V6S4Mg00W>S4Ng00XDS4Op,1Mg00YXp,1Rg00Z\!#IH$[9S4PQ2P!#]V$!s1&4hold!s3%Q3H!s/&1E!s/&2M!s/'J!xF$PO1O3!s$,S4Qg00[YS4RO3g00\`S4Sg00]cS4TO4S4UO3S4Vg00^gS4Wg00_oS4Xg00a7S4YQ!s%~Yg00aVS4Z!#Hd$[O1S4\O1S4]O1S4^O1S4_O1S4`O1S4aO1S4bO1S4cO1S4dO1S4eO1S4fO1S4gO1S4hO1S4iO1S4jO1S4kO1S4lO1S4mO1S4nO1S4oO1S4pO1S4qO1S4rO1S4sO1S4tO1S4uO1S4vO1S4wO1S4xO1S4yO1S4z!#Lk03Q1B!#Jn-{Q4aQ4X!uN'!sY$|O1S4}O1S4~O4S50Q4PQ4MQ!w$$b5S51Q4~!$;N$52Q3U!s_$ZO1g00c=S53Q1KO1O4S54!s_%g00dEQ2vg00eMQ!sF&Q!sN-5!sN+f?S56g00gGS57Q51!th'}O1S58O1S59!tG&:Q3U!$53%!#g@%5;O3S5<Q57!tm$KQ2@O3S5=O2S5>!u9+Q!s`%!u%&!tT/?!sJ&!t]'Q56!sr$!tP$!tK%@O1S5AQ3UQ!t;%BQ57Q59!t;,CO2S5D!sf-BQ!tO%E!tO-A!tO:F!tO:zQ4{!x3036!x-+5GO3S5HQ!tH%I!s_-H!tH&J!tH,!xz3|!sm,KQ4a!tZ$1!#R,03!s+,3RO1S5LO!#QI25MO1S5NO4S5OQ2QQ4MO1O3S5PO3S5QO3S5RO3S5SO3S5TO3S5UO3S5VO3S5WO3S5XO3S5YO3S5ZO3S5[g00hMS5\Q!#3q$Q1?!#3X%{O2S5]Q4aQ3HQ3Hp,4C416g00iWS5!#7h$HQ2PQ2x!s2%f0O!#7Q$H!#@A~!#@A>!#:NB!#:+@g00j5S5_Q!#uX'!#t|E!ur$1?f0!#tv$5`Q5`O3!#9y$!#|%$O!sa%!#9e~!#9e?Q1`Q3H!#nb%4:Q2@g00j\S5aQ4aO1S5bO2S5cO2S5dO2g00k<S5eQ3HQ5dg00k_S5fQ2zQ3gQ1J!s=%O2S5g!#ut$!s<+!t--!$#?$5hO2S5iO2S5j!s~$lJS5kQ3gQ5g!s+$jg00m3S5lQ3!s7$2tp-0Q3gO2O3g00mYS5m!w&$PQ1JQ2Pf0i2M1x!wC$M!s9%!#;P$n>S5nQ1Jf1f0O2O1i2N1y!sM$N!sS%S5o!{&%Q2t!zj%O2S5pQ5dQ5ig00n\S5q!t9&!s%/1N!tE$!t@&!s19!sJ$!s%$t!t\%oBS5r!tj+oeS5sQ1N!tj&4O2i2O1m!sc$Oi2P1n!s1$PQ1GQ1G!tn&1GO2Q5cQ5hQ!tf84:!tfE!sJ$!tf+Q!ta'Q5sQ4:!t\,!tW%!tR&!x%$!sW&!x2%tQ5b!yH$10IS5ug010nS5v!tY,5aQ5a!tQ:5v!tK'af0O1!t;&MS5wQ4aQ2@Q5tO<S5xOBOBS5yO<O6!#3@~>Q2?!#kR%!zZ%z!#kR+5h!#kR'5!$M225{!#kR/5h!#kR35|!#kR/5!$M225}!#4`Z!$+/Z!$'AI!#hD,29O1S5~O3S60!$'WU!$'B'2<!$'B~!$'BK!s+$!#5X%i2Q!#dZ&!t:%Qi2R!s8&1!#sZ$RO4O3O6O8g011MS61Q2Sg011gS62Q2hQ1Z!#<l%63Q63Q2zQ2xg012JS64Q63O1S65g012lS66!#<7%g013lS67Q1?g0150S68Q4UQ4zO2S69!#<M$6:O1S6;Q4aO4g01!sr$f0O2S6<O3!#9S$g016VS6=f0O1Q!si&~O2S6>O3O2i2S2bs!wS$SO2eQ4N!#=]&4UQ50O4eQ4LQ4MQ4VQ54Q5Zg017SS6?!sM&!#d0$:Q3Hp,2Zs!#Vj~!#Vj~!#q&D!$4b$c!#y^&6@!#P}HS6A!#WB+!~<$f1O2S6B!#Py4S6C!#WO~!#WOH6D!#BZ~!#BZ@!x'2!#~^U4C!#BWA!#7I%1:O2!#~K&!s+$!w1~!w1=E!w1&!$>-@!|<~!|<T!#hQ=jO7S6F!|[I!#gW%!#zQ-6O1O3S6G!#ZjP!$0P&f1Q2|O2S6H!#g&%1!#g&$6I!$IQ2!#qt-!$b7'!#qq-6J!t6$!y,~!y,CK!#Ll~!#Ll^!$CqVcQ2m!#L~+S6L!#`aGD!#nR,!#>}CzQ1Mf0Q5`O2S6MQ1JQ5`Q4F!#?+%!#M]~!#M]OO:Q61Q!#>=,Q65Q!#>''Q67Q1?!#=6%52O2S6N!$,[$6OO1S6P!#W#&O4Q!#=r+Q!#=m/!#WA&2S6QO3S6R!#GW%!#=o54!#=o05Q5Y!#JY&KO2!t''QQ6QO3!sb35O4eS6S!se->Q5XQ!#U$-48!}>%Q3QQ5;O2S6T!$Ec$!s;%H!#J;$6UQ3V!wm%!#UKX!#wQn!s%;Q2!#MN-PQ2Rg018hS6Vg019TS6W!#BB$:=S6X!sJ$dO2S6YQ!s?$Q!s:&aO2S6Z!s4'!x8&2S6[O3O3g01:fS6\O2S6]!t2%Q6V!sg1cO2S6^!s:'!sp+^O2S6_O3O3Q!sf%`!sf4^!so1bO2S6a!s:1_O2S6bQ6_O3S6c!st-d!st4!uN+!si+bQ6[O3S6e!s^-f!tT=a!tC'!}e$g!s[-h!s['!s/b!tK+d!vj:eO2S6i!vj4ZO2S6j!t_-k!sf'!s/t!xT+`!s/4]!sJX!s/b!u`}f!s/F!v>>]!snO!s\-!#:e%!#n[-!s$~!s$<S6l!$F2+1;RS6m!z2$!s+$!#F^%f2Q!$ps$4O2S6nO4f1!s7&3O2O4S6o!#BtCW!#=/U!$Yz-!$pE$@O2S6pQ2oO!$+A&!#CT+!t0\!$H$'!sr+6@O8S6qO8!t+D!$AhO6O6!#?qDaQ46!#?q'rO7S6s!tTC!$0[Q!tk97!tkD!wO/!$K_%2S6t!$D|&^O2S6uO3S6v!$1'/S6w!$1-<!t@A!t#$4=O2S6xQ2mQ6t!sz+y!u>;8O6O7O7S6z!vU~!vU,9O6S6{!vXG6pQ41O3S6|!$4BI!sz@!v/&!$vh&!tm;:O6S6}!$HF0!v+~;O6S6~!y^N!%-f%2S70Q4CO3S71!v<m7!#`s&S72!u$;<O6S73!v?_!tV@|!zu0!sSBv!xA0!t`~!v8,!sSA!wS%!t`~!t3-!vBO!xG-4!#8QE!$lnYa!|mE=O6S75!tQ~!ua/6!tT;>O6S77!v#~!wd-!tQ:?O6S78O7S79!tT+!x{W!$CP15;O2O3S7:!#>H+70Q3IO3S7;!yGH!s[&;Q3=O3S7<!#?9,cQ43O3S7=!{E+O8!s$5S7>!$dbDT4__x!#P2$Ti2U4__x!sB%Ui2V4__x!#[T$V!#[Z%B012Ji2W4__p!sN%Wi2X4__p!sN%Xi2Y4__p5!s4$Yi2Z4__p6!s4$Zi2[4__p7!s4$[i2\4__p8!s4$\i2]4__p9!s4$]i2^5__p1!#qy$^!#PSM!$iC%?f3Q1D!$X4$!$k3%f!#o_'S7?!s/%Q2zf5Q1Jf1Q3cO2O2S7@!$F-%7!#^&%4Q3^O2!$F'+!$EJ$f4O2S7Af8!s[%B!s[&:!s[&6!$Yt$7C!s^46O2f;!s9$!sX%=!sX&5Q1:!t565O2f>!sU'!sP%8!t&$f7!#UG&f7!#@O$7D!t\%!sP,9!sP51:O2S7Ef9!sz4:O2f9!sP+9!sz&F!sz&!%25';O2fC!s7/:O2fE!s7/!uo$GfGO2S7H!t1,;!#WQ$7IQ1?f<!$&m$7J!#W\'7JQ2@O2!sP%3UO2S7K!#tX/!s+VS7L!#bz3T!s+$U!s+$V!$?'-!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!$mN&FAQ20O2S7MQ4?Q3q!uF%!#qo%O2!$V~$7N!%Bo&!%NU&<!sA+OQ!%@K%!$1O%!z,$!sA%PQ1_Q3`!$nO&FA!s}$3Qf2fGfHfIfJp,3DZF!s+$Sp,2DSp,2HZp,2HSp,3HFAOI!~M$!$-]~!$-]A?Q3H!%>O$7Qg01<0S7R!$|[$7SO6!#]c+!#_L%!z_$T!yC&U!s?$>!se&V!yD+6>!#]z$7W!yR$T!yH&XO2!#_s4>!#_s0?Q5WQ!#v_,!wT%Q1Ep,2Zz!#gC~!#gC?6AQ6CQ!$str!s+$!$],~!$],^!#tLr1!#<D'!#tL@<!#tL~!#tLH!#tI~!#tIw!#t&K2Q2mQ!#soX!#se-<O2S7Y!#seC2ZPO2!$}F/7Z!t-$!|P~!|P~!|P`!#sdy!%L@+7!sVCp!}=$2!#N1,!#sdJ!$aN$DO2S7\O2S7]Q1JQ7\Q49!#sn02ZP!#so~!#soh7XO1S7^!#sY2!#s7>?!#s73VQ!#rb/DQ5U!#rb%1EQ!#rb-2M!#;r%_f0O2S7`!s>&1E!#;i%aQ3Y!#re~!#re=!$\`3!#I8G!#h5%!#o{7[O!#mW'7b!sP'!#l13!sA,h!sJ4!#pB4Z!s/'gQ6b!#h$$!t0&c!sv'c!sv4!s/=!tK+!s/>!tT,i!uS-!#p+,7!#pl&7d!sY=^!#s',!s/%_!sk&!so+!sc=Z!sc-j!ul0e!t@Fg!s[3!#m=&!s/5!sm,gQ6cO3S7g!sZ&!vP+!w-5`!su4d!sA3!xA6Y!uS-!#v/,7i!sk'!s/5h!t-3!s/6!s\Ge!s/F!t$5b!s/~!s/P!#r0~!#r0M!#:Y'!#qz$!#q_$2O2S7jf!s;'6nf3!#DN&O4O4!#qv~!#qv,sO2S7k!#Z&%l!#EA'!#q,&!#q$E!#otD!#lgr!#lLH70!#lL$7m!#i6I72Q!#k_v!#kDH7k!#k4%n!t|0S7o!#k7`k!so+pQ!#jt|!w&%!#br+!#g'F!t6]!uK+!sSBn!#hh/!t`zn!#jJT!u5'O7S7q!#gIY76Q!#i]~a!w'-!#i?F!#h3a!#gu12oO3S7rO!#guMr!#4q%s!w$$!#gg@!#N}GT!s+$U!s+$!#gL/!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$!#fcY2@O2O2Q!#fP'7@Q!#ee34!#_V$!#e3+7A!#e[47E!#eT37!#eT17C!#d{&7Df6!#dq07!#VW$!#dq-1:!#eT$!sM/:!#e@/7Ff:!#e609!#e6+7GfEO2Q!#ds'!#di&!#M>$t!#di+t!#di$!#d_d!#d\~Q!#dO'!#d;$!#c~$!#ci$2N!$IZ%FA!%}F%Mf2fF!#ci~!#ciq1E!#c&%uQ7R!%pc$7v!#cd5AO2S7w!#Np%x!s?-9O2S7y!sk&z!xJ,y!#O+%{!s4$w!#co%|!#co6D!#PS0EQ5T!$C}2!#P+$6U!#Oy~!#Oyv!$7O+Q!$6o~!$6o$70Q3=!$6d4!#Ci/!#vXD!#5r~!#5r?3A!#5c,L!~1~!~1D!#nt/!~1~!~1v7QQ!#n\,7xQ!#n;&7WQ!}49E!}41FQ5SQ!$e^32J!$e^$6DQ6EQ!$VJ~!$VJ~!$VJ>!%zB'7}!sVA!%DI%D!#adZ!#5m$~O2S80Q1JQ7~!$VT~!$VT{7|O1S81!#acNF!#ac3R!#ac0IQ5Q!#ac7!#yW$5GO2S82f0O2S83!{;$aQ5]!#8_^!zTn!zW5!#UM$7jf!#ru'O4S84!%M~Z!#MMD!$m^'!#GwF2cQ6uO3S85!#M[/S86!#92,!$2nfGO2O3S87!t5$!#IiH!#I[$!so24{!so%8!#Iq,!#:iF!wd&!#5h%Y!$[x+f0!$+[$89f1O2S8:!#Fn-1!z,&;Q1?f2!#F:$8<!#@n'8<!$'}'1!$v2$8=O2!#rS5T!&7j+FA!#96$O!&4\$!#8s~!#8sAuQ!#Ck19!ud&>Q!#CJ&7{Q6:!#8~6I!}|1JQ5P!#C42!}S%6U!}S~!}Sd!}>z1!}>1!|[d!|E&!$<#H!$;q$!|/a6I!|/$!{s-!{i'3!y8$?!{i,?!{i%!{_?!#M3+DS!{]~!{]J!#AR/8>!#AR-!{R9J!{R1!%?~'Q!%?=45KO2S8@Q4aQ5MQ5Mp,4C488!|%&5M!w'$x!s2%!%?8~!%?8J!$-6_!#8#$MO2S8AQ5_Q8A!z^+!$-A9!uq'Q5MO3!$-D~!$-DG1`!tY$dO2Q5e!s1%Q!%>L$!#Z?$!uQ%BQ1J!sN'S8!#X'%!s<,iO2S8DO2Q5kQ8BQ8C!s+$DQ5l!s/$B!%>7%8BO2O3Q!%>22!xn$!$s]$o!v6%!%9K&MO2!%=X$Q!%92~!%92,5zQ5{Q5|Q!%7v>!yFC!#beYm!yR/!#5_?AQ2aQ!%7j,!z%=!wk-!%7\$!z-~!z-H!s+$Q!s+$!%77'!$w\F9Q5KO2O1S8EQ4a!$wI>NO2O3!#HH<OO4eg01<QS8F!#4{$O2O6!s$;g01=2S8G!sh-!%Ov%0Q5[O3O4S8HeQ8Hg01>9!#5s%!sH&O!s/'!%P>&!%P[+!%QE'!%QW'!%R+&!%RI+!sJ+!%SL'>!sA44!t\,!%P5'!s$;S8If0O4Q!uC08IO4S8JeQ8JQ3_!wC$2Q5~O1S8Kg01?GS8L!%]'$1@HS8MQ2h!&G?$8N!%R7&YO1S8OO1S8Pg01@kS8QO3O2S8RQ67!&j6$1O!xI'8KQ!sw%Q8MQ!sj+3DO1O1S8SQ!sb'TQ67Q3UO1O3S8U!sc:24!sV+V!y>$EO1S8WO3S8X!t>=3!sL$Y!sa$S8ZO2S8[!tx$4hold!t@%\!se>5O1S8]!tH+^!tx$Y!s^%_!u]>4O1!s[+`Q67!&KT$8aO3S8bQ1SO2S8cO2S8dO2S8eO2S8fO2p,2H9Q3_Q8UQ8fp,3H25!s5$XQ8ep,3H16!s5$\Q8d!sD$!s5%_Q8c!s5$2!s5$bQ!%0M$7Q8QO4!s$,!t}-RQ67Q69!wr2!wN$!%%2'3UO1S8gO2!sL2!wD$7y!s<2[!sb,4XQ4|O1S8h!sb4^!sL+g01AGS8iQ5AQ8gO2S8j!sT4`!sz1YQ5@O1S8kO1S8lO2S8m!sW$1SO2!s$,S8neQ8neg01BOQ4U!w_$4Pg01CWS8o!%#D$D7S8pO2S8qg01E?S8rQ2PQ8pQ8PQ4zO!|x$8qQ!s=,SQ8g!s=524Q59!sT6YQ8h!s=6]Q8j!s=5!yE+lO4Q2QQ8q!%fD18sO3S8teQ8t!}m$zQ1_Q7M!#=,$!#=Q&!{8'2S8uQ1J!%g`&2<O2S8vO2S8w!sU&!%U8111Q1CO1S8xO2S8yO2S8zO2S8{!sU'kQ1JQ1EQ!sB%|O2S8}!sB&!&,f'!sq,3Q17O1S8~O1S90O2S91O2S92O2S93!s]'L!s]$J!sy%94O2S95!{{%96O2S97O2S98O2S99!%vK$!ug$!$Ni~!$NiDf0Q7M!#R'&HFAO3S9!#<%$!$EQ~!$EQd!ui/!v;A!%@>~!%@>C!#c0B!&D[1|!|2$!#ZX%9;O7S9<!#P~'9;!%@>T1Jf0Q20O!zg$=!$aX$!&v|1!$KS4FAO2!y%2!xE%!#cF~!#cF@4Q3_Q8wQ9!#9>$uQ8v!|F~!|F@!y=s6@Q3n!#r>-@!xUR!#6$$f0O2S9?f1O2Q!%O^6f0Q8v!#6>%p,2Hh!#Tn~!#TnG!x-~!x-~!x-4!~EI!#LX'S9@!x[-9@!~2[<O2O2!~/&<!~/:8u!x_~!x_T!}{&{Q98Q3_Q3gQ8zQ!&-1+FQ1GQ8xO2S9A!%cx+8xO!%cx&8y!$,+0S9B!%cx/8x!%cx39C!%cx/!sh0!sF$D!z>~!z>s!$]RJ!%dc41CO1O3S9E!#St&!$]eRJQ3L!v\3!&4d&!%R%~!%R%F!s+$!#T<'!yy$}Q97!yy$kQ8|!#3nS!&]0H!tQ/S9F!t4&9AQ9BQ9CQ!yp~!yp~!ypB!$^X$!y]_2~!y];!$cw~!$cwF!s+$!y]093Q96Q!&Pn$92!#:M~!#:M~!#:M2!xO@43!$B+/Q3nO7S9G!#@&`3U!#wC%UO2S9HO2f1O2S9I!#@5:3ZQ2MfO!#@-~!#@-Y!#:B$!#Of$J!#:B+90!#:B'91!#:B2K!#:B/90!#:B4L!#:B/!sh0!sF$M!#AN~!#AN~Q6r!$Jg-!#LzP8~!#Lz,!#A[Y!%/2$!#A[$!vv2!z,,2NQ2MfK!z,~!z,H!s+$!#4-05Q1SQ3_Q2LQ94!#U}~!#U}?!&[c~!&[c@S9N!#<E~!#<E~!#<EO!$99$!#B|_@!#B|~!#B|m!#f95!#Qv%g01E_S9OQ4UQ4yO2S9P!#6T$9P!#Wg%!sT/Q!sO&|O2S9Q!sO&Q!#M+&!sO6}O2S9R!sO&R!vL$!sO858O2S9S!sO&S!sO>@O2S9T!sO&TQ91!sO:8kO2S9U!sO&U!sx'!#f]19VeQ9Veg01Fc!#qX%8oQ5vQ2PO2S9WQ8r!s4%Q4yQ20!#eF$!s=0|Q2<!s=6}Q8y!s=558!s=9@Q91!s=58k!sT%2QQ9WO1S9X!#fH/9YO2S9ZeQ9ZQ8QQ1SeQ1Seg01GlQ4UQ9XO2S9[eQ9[Q3_g01I5S9\!#qw-rg01J=S9]Q2uQ5Hg01KCS9^O4S9_O4S9`Q2zQ!sY2Q!sT&7Q!&JL$5;O3S9aQ!s]%bO4S9c!s]>=!sO&dO4S9e!sO><!sO&fO4S9g!sO>C!sO&hO4S9i!sO>B!sO&jO4S9k!uQ@8lQ1KQ11!#tP$9lO3S9m!se&nO4S9o!uY@2vO4S9pO4S9q!u0@!sO%rO4S9s!sO=9m!sO&tO4S9u!#iQ%vO2S9wO2S9xO2S9!}q$zO2S9{O2S9!}W$}!#ie%!$&k$!'aL%82!}e$!#G~~!#G~w!&1BP!$6|+!#7|N!&1<&Q8=!#7|7!#ki~!#kik!w{~!w{T!#je,!$<NE!$,m+!w{O9=!{=$;!#_v9Q!#jc~!#jcI!#:9'6:!};&>!#;z%eg01KcS9~Q4UQ5HO2eQ2up-0g01LhS:0!~a'_O3g01MES:1!#3%+g01NIS:2!sK-S:3O4Q!su%:3O2n010!s#$20101eQ9`eQ3_Q9cQ9}!~z,!'?z$MQ1?Q3[Q5;O!#3&~!#3&}!#S9,!#3&E!$n|+!z,HS:4!z0'I!vV&!'J@$UO!$BW6IS:5f0Q3]Q3[fP!#ld~!#ld~!#ld~!#ldv7=Q2a!%D/,!#RfI!$un$!#4-QS:6!#RY0Q9H!'U-'!$Qt&!|Z'!y677!&y9$3U!}7%!y>~!y>L!#4[/O!~t+6N!u@,O2e!#3g%9a!#4^'Q!#4Y+bO3Q!#4T-Q!#4O+bO3S:8!#4O+8!#4O5c!#4O$eQ9|!$R//2zQ9?Q!$R/$2<O2S:9O2S::!wR$H!#o@%:9Q!&vKU!#g-~!#g-on!v,$J!$|q$:;!zr0S:<!#QxS!#8@$L!$PO$!vs%=!#R'~!#R'YS:>O4!$PF'!z^+!$PF,!zV%S:?!zY'5=!zY7d!zY=dO3S:@!zY,@!zY6e!zY%gQ9{!#<&,!tT&6T!#;z~!#;z8!$J3%!zA$:4Q!#9g$XQ3QfR!#9g~!#9g~!#9gW!u~06Q!#6W-VO2!v-~!v-M!#6W-7X!zw&U!#6O15<!zt7f!zt=fO3S:A!zt,A!zt6g!zt%iQ9z!$lD/!#6O'7a!~Z&BO2S:C!#6O,kQ:BQ!#vc'!#6O~!#6O~!#6OB2p!#6O%D!#6O1E!#6OX2~!#6O-F!#vs~!#vsYS:GO4!$hN'!zV,!$hC+!#6O&H!zY+C!zY7h!zY=hO3S:I!zY,I!zY6i!zY%kQ9y!#6O,Y!tT&_!#KK~!#KKC!#6O+ZQ2MfQ!#I8~!#I8~!#I8b!#6O2YO2!v-~!v-M!#6O/|!yI&x!#6O2B!zt7j!zt=jO3S:J!zt,J!zt6k!zt%oQ9x!#6O%2J!#6O/1?Q2JQ9lO2S:!+8c$S:LO2S:M!#6Z+2LQ:LQ!#px'!#F'~!#F'~!#F'C>!$hu%!v+%NO3S:O!#6e1P!#F6Y@!s{$!v~&Q!#F6~!#F6[RO4!x|&1KO2S:SQ7R!$Ys$:T!#6x-1?Q8m!sJ&U!#N4'8m!uX,O2S:V!#N7'm!{=7n!{==nO3S:W!{=,W!{=6o!{=%qQ9w!#N72::Q2zQ2CQ!+75%1NfS:X!t8'67f0O1g01OfS:Yg01PFS:ZQ2@!uG$O1S:[O4Q2vO3O2S:\O2!{l-z!#Nt$!#qx%!t/&Q!t&/!%}B$:]!$eQ$2vO3S:^!#8e~!#8eA!#WtX!&|AF:<!&{YQ:!#ht1!&{Q~!&{QG!xA$CQ:^!wd~!wdB!wa2!%}_SmQ3!$6E'!wP:Q2C!&r}~!&r}G:_g01PcS:`!|8'3HQ4aQ4JQ:>Q5fg01R2S:a!'?@'4a!#3]%!$`n%2@O2S:bQ5m!#yc%:aQ5aQ1Mg01RLS:c!s`+!sX+!&g$$1!&JV&:d!'06,!x_~!x_~!']K%!uI,e!xoI:b!xo~!xoJfO4S:gQ8K!#9<%3Hg01RnS:hQ5~f0O2S:i!$%3$:iQ!&4t$5bO2S:jO2O2p,2WSf1g01SXS:k!sj+Q!se%!v'$lO2S:m!sh$lQ:jO2S:n!#7O$!s<+6U!#:8$oQ5kQ:mQ:n!sB,!&l:%!'6z,@O1S:pO2S:qO2Q5nQ:mO1!$}%@:lQ:l!z9&!t_%rQ:jQ:q!'9q81?!';YE?!sV'!'9q31?!'9q8S:s!'=8%5pQ5bQ:pQ5xOBO<O6f0O4Q:o!#:,~!#:,C!#:04!%5mD!$E=V3JQ!&QxM0Q2aQ:;!#kP5!%IU[!tIP!%IR,S:t!#E:G!%6B&!{t%5`f1O!$?m%1?Q5`!#63%uO!%`4'f1f!$@8%2Q6I!{r%v!#E`3Tf0!|f&GO2S:wp,1SfEO3S:!'_l$!#3L~!#3L?i2_3Hx!#4y$_O2i2`2H!'F@$`!|;%O8O4!#eQ0:?!#C0<7VO1S:yQ!#Cv,O2e!#Ej05=O4!#F94p!#F9<pO3S:z!#F9+z!#F95q!#F9$sQ9v!#]y2:CQ!#EI4kQ:B!#EI;8W!#EA-{!#EA~!#EA~!#EA<2qQ:E!#EAO0Q:F!#EA2!sX%!#EA~!#EAG{Q:_Q!#A<+1EQ4aQ9FQ:GQ!#;d-1EQ!#;U01E!#;U%|!#;U&Zf1Q!#;P'1E!#9e%}!#;F&|O2S:~!#;F%!s<'7a!~R$;0Q5kQ:}Q:~!sB,!t3%:pO2S;1!#;6%}!#;6H:rQ:|Q;1!#;'_:sQ1E!{o$!#C?$EO2!#:Z6;0!#:Z~!#:Z~!#:ZO2p!#97/S;2!#:]GD!#:]K!swI!%Rk1!'ec2@O1S;3!'_3';4O2!$SS+7!#:bU7\!#:b/7\!#:b$;5!#:b+Q2~!#:c+1?f1Q!tE$!%J'9Q:w!+30$E!$T$~!$T$K_!#8%%!#:N1!#iP+:H!#:N=zO1S;6!#:N@C!#:N6r!#:N<rO3S;7!#:N';7!#:N5s!#:N$uQ1S!#ax2:MQ!$KO+lO2S;8!u16f0O1Q:YQ:ZQ9l!#Y]&;9!u=-!#;7/2LQ:L!x^%!su68aQ4]!#;7&;:!#YR~!#YR~!#YR=?Q:P!#;7OAQ:Q!#YR~!#YRY;8Q;:!#YR~!#YR~Q2mQ:N!#SaB;8!%Pe~!%PeG!#?4+2JQ4]Q9NQ:RQ5fQ!#YE-]!#YE0!}a%;!#YE4Q!#Y@5:d!s}$!#R6&!sb%<!#Y;~!#Y;~!#Y'$!xHF;!#Y'~!#Y'G;=O4!#DB+2J!#DB12JQ5aQ4]O1S;>O2S;?!#Xy,!#DJ+2J!#DJ$;@!#Cp%;?O2S;A!#6_%!s<':K!#DJ$BQ5kQ;@Q;A!sB,!t;%!#C6,9lO1S;CO2S;D!#DZ$;@!#DZK;?Q;D!#DZb2J!s%$!zP$2JO2Q;>Q;CQ5uQ!'joKw!{=&;<O<!#E8-B!#Xl~!#Xl~!#XlP>!#XlTO!#E54!#WQW7~!#Cm0~!#3[%EO2O2Q!#W96Q!#Vz~!#VzF!s+$!#CE8:SQ!#uu&:V!#@C967Q:UO1S;FQ!#A-/!#CE19m!#CE6t!#CE<tO3S;G!#CE+G!#CE5ue!$j/1!s$'g01T?!s}-!$g4$!t$$O2S;HQ9_Q4PQ;HQ9b!s/'d!s/'f!s/'h!s/'j!s/'n!s/'p!s/'r!s/'tQ2QQ;H!%Y48S;IO4S;JeQ;JQ4LQ8o!s%$pQ2PO2S;KQ5vO2S;LQ;!sB$!s7$p-0f0!sM+p-0f1g01UHS;Mp,3RNGQ8rQ8KQ5vQ!'VT,f1O2!'z}$f!'y=%a1si2b1kn200112N00012112a12bi2c1a!s?&c!s?'N12P!xu$cS;NQ8r!t]%!t<$pQ2P!+-x$O4Q4aO4S;O!uw$L!sN652Q3UO4!&$a+S;P!sS<4~Q1K!s{+Q!s{=:!s{4R!sS=9!s{/S!sN=A!s{4T!tx=zQ5!s{,U!sN<8l!tK&]O4S;V!y5$LO1S;WO3S;XO3S;YO3S;ZO3S;[O3S;\O3S;]O3S;^g01VMS;_!xX%!&}g&Q!+06$5bp,3FpF!#jW&bO2S;`Q:f!#JN~!#JN^!#h6[!$f|'!$-aF88Q3=O3!s^$5!#7v,!#K1Cz!&2m,4{O2S;!#wJ&?Q;a!%w<%!&mX2FA!&2s~!&2sI!~i6!'xt$O2S;beQ!s&'4LQ;LQ;NQ;PQ;]Q!yn'Q1?Q1q!%2w$;cQ11Q19O1S;dQ3\!+:i+!#H;'O1S;ep,4FpSs!z:&;eO2S;f!#GW~!#GW~Q2mQ:e!#GWB!#J},!#zA'!#Gi~!#GiHgg01WXS;hp!,R;';ig01X9S;jQ!+9$%OQ1KO3S;kO1S;l!s<%!sV%?Q!+k1$1qO2!,NP&!sk%mO2O3!#@7$S;ng01XRS;o!sG-pQ1!%RV+Q;m!#I1$;m!sE$!#T\&S;qg01Y9S;r!sa-sQ1J!td&2S;t!sl$!s7$!sl%M!sl$!&Q6,S;ug01Y`S;v!sl-wQ;k!uX'q!uX$!sT'xg01ZFS;y!sT-z!sT,;mp,1S!sU,{Q1q!s>%!s+$hQ!,%`&;|Q!vM'!s:$!vL'3[!vL$!sN,}!vK/~Q;o!sA+<0!vE1!,T:%;}!vE1<1Q;r!s[,2Q!v40}!v4&}!v41<3Q;v!s[,4!uX,3[!v-/<5Q;y!sN,6!v$-}Q3H!sN,7Q3[!s=&!v#%!,P'&<8!v#,2J!v#,2M!v#%!sN+9!v#-<:Q;o!sA,;!v#0<9!v#%<9!v#2<Q;r!s[,=!v#0!s[%M!s[$!v#0>Q;v!s[,?!uW,2M!v#0@Q;y!sN,A!sN,<9Q2J!sN,BQ2M!s='!v#$!,,v&<C!v#,1E!y$-Q!v#%!sN+D!v#/EQ;o!sA,F!v#1D!v#&D!v#2GQ;r!s[,H!v#1D!v#&D!v#2IQ;v!s[,J!y$-Q!v#0KQ;y!sN,L!v#-DQ1E!sN,MQ3Q!s=&!v#$p!,W#+<N!v%+!s<&!y++H!#3S%!sR,O!v,/PQ;o!sC/Q!v/1O!v/&O!v/2RQ;r!s]/S!v11!$iU%<O!v12TQ;v!s]/U!y4-H!v30VQ;y!sP/W!v5-O!'+]$!sR+XQ2H!s?%!v7/2@O2S<YQ!#6y'!$Al$3S<ZO1!vJ52@!,Zr'!s`%[O2Q2!yQ0\!vJ+!sH%]!ue$!,\H$Q2zQ2EQ1JQ2D!s7$!uk,^!vJ+!s]%_!sL$!$CI$!vR&2@!t9$Q1MQ2!y]3`!vR+!se%aQ<Z!v$'!#3a0b!vR+!sP%c!sP,2D!vR2dQ<[!s?%!vR'!,a6&<e!vQ-4!vQ&f!vQ,!#:I'24Q!,fF%!s^%gO2Q26!vO/hQ!#:D%!sG%i!vN'4!vN&7!ur$6!s7$!ug,jQ!#:?%!s\%k!sK$4!vM04!t7$!vM$6!vM2lQ!#:7%!sd%mQ<f!vL'g!vL0nQ!#:2%!sO%o!sO,26!#:2/<pQ<g!s>%!yv+!,kz&<q!vK,1]!vK&r!yv-FA!}B']!yv%!s`+sO2Q1a!vM/t!yv%!sH+u!vN&1]!up&b!s7$a!s7$!uh,v!yv%!s]+w!sL$]!vO/1]!t9$!~4$a!vO2x!yv%!se+yQ<r!vP's!vP0z!yv%!sP+{!sP,1a!#HO$!sR+|Q<s!s?%!s+$!#E],!%F8-9JQ9KQ9LQ!%O92!#EQ,!#E{/!#Eu,!#Ec,!&^vA!s%84P!+#9$ZlS<}!',4$g01[XS<~!s1%\A!s-&b!$@R&=0!'zQ&hO2S=1O3S=2!',o&!s?%fO2S=3!'0++!ss$Q!s_,[O2O3S=4!#W'$!'-_'g01]@S=5!s1&i!tr$@O2S=6Q6jO3S=7!t61iO2S=8!'1<2!t<,^O3!sW1\O2S=9Q!t1$Q=6!'~z$=:O3S=;!#Xb&Q6\O2O2S=<!v<%Q!v7'Q!u],!+#6,!u<4Q!tt+!ti+=1!ti3=3O3Q!tB6=!tB&!s/,<!s/4!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!'9D,!';h-!s/%_!|v']O2S=>!{B-S=?!so'!s/>!vQ~!vQ~!vQWgQ!+5N-=@!sY'!s/b!w'G!snG!uod!#XN%O3!s$~!s$~!s$kS=A!#[I'!+0K-!+0Q04!'=e/;O2S=Bf8!'=Z-!+0t'6O2O4f1!sm85!sJ&9!sJ$3!sJ0!s@%:O2S=Cf;!t%,f7!t5/O4S=D!#uQC!s=8g01^RS=E!#e$U!$:G$]O2S=FQ5_Q2`!#dS&6!$lxH6t!s]$nQ2PQ!,J1$=F!'?}%3EO2O3!'@2&YO2S=G!%gd,S=H!t1,!ueOQ!u`]24O2S=I!u`X7k!u`4I!+1-+8OO1S=J!uh$6p!u]0K!u]Z3v!$S\`!'#]$!to$;3O2S=L!#jWG=LQ2a!+6|+!u:%M!wq~!wq33u!wf2S=N!$tEN7kQ3IO3!wt33uQ70O3Q=LO3S=!#}s'8!wd~!wdJ1AO2S=P!wdIP!wd6Q!wd[N!{a[3uQ2cO3Q=PO3S=R!vkL!'HDP75Q!+:D>6yQ77O!'Ibs78!y|G!x%&5O2S=S!'Kk$=TQ!'Im/=UO!'Im^=S!so+V!++O:@O6S=W!uzu!t=:AO6S=XQ!'L>>7p!sc;BO6S=YO!'I:y!wC%!'I:O!w#+O7S=Z!tc}!'LYO!tc0[!tcC!'KAE!u~@p!#6i/S=\!su`=G!su2]!#5z_7=Q!';?-43O3S=^!t'+_!}]G=^Q:eO3S=!'<3-=!#>M%;d!$T11!s$5S=a!'K6Zi2d4__x!+34$di2e4__x!+34$ei2f4__x!+34$fi2g4__x!+34$gi2h4__x!+34$hi2i5__x!+34%ii2j!s5$!,rh$j!s+$!'=NB!#]2U<rg01_6S=!-O3%S=c!#_N$f3!#b+'f;O2f4!#au,=dQ<fQ!sY,e!sY&6!#f,'!sY$7!sY/f!#l\-f;O2Q1Jf;!#lZ0=gQ;k!s~-h!#a%&?f8Q3GO2!#n''f5O2f<O2S=i!t1'!t-0<!t-%<!t-0Q!sw'f:!so,6O2S=jf=!tz,!'NN%!-Hk$!tH$!+6:68O2fB!s9$!sU%D!sU&=!'OM2!sU%=O2S=kfE!sX-G!sX&<!+648<O2fH!sU'!sP%?!'OE$;!#e5%?f;!tj$f?!sM1@!'zY$=lf>!sP+>!'OY$@!sw4:O2S=mf=!sP+=!sz/!vM%AQ1K!&oS&f!#oA$!w1'?f>!$+q$=n!sw%!s3%o!su'Q=o!$%n+!s6$n!}D%!w\+!s+YS=p!sG>!$AW'!s+$!'E>-d!s+$e!s+$f!s+$g!s+$h!s+$i!s+$j!s+$!'EhAf0!'EG4fBfIfkf!#q9$fHp,1SfAp,2FAflfsfGfNfpfqfwfxp+01Cp+01Dp+01E!'Eb53HSap,4HFAaOOS=qpB!$,H~!$,H&i2k2r!t-%ki2l2q!s2%li2m3H4!,QK$mi2n3H4!$ao$ni2o3H4!#5x$oi2p3H4!#63$pi2q3H4!$/Q$qi2r2r!u5%ri2s2q!s2%si2t3H3!u6%ti2u3H3!uI%ui2v3H3!u\%vi2w3H3!t[%wi2x3H3!sg%xi2y2r!tg%yi2z2q!s2%zi2{3H3!s3%{i2|3H3!u$%|i2}3H3!u$%}i2~3H!$om%~i303H3!u$$30i312r!sY$31i322q!s2%2i333H!w8%33i343H!wK%34i353H!w^%35i363H2!tN$36i373H2!sg%7i382r!tM$38i392q!s2%9i3:3H!#9h$3:i3;3H2!tY%;i3<3H1!tA%<i3=3H1!tA%=i3>3H1!tA%>i3?2r!sf%?i3@2q!s2%@i3A3H1!vN$3Ai3B3H1!tf%Bi3C3H1!tf%Ci3D3H1!t[%Di3E3H1!sg%Ei3F2r!tZ%Fi3G2q!s2%Gi3H3H!,4L$3Hi3I2H!te%Ii3J2H!wt$3Ji3K2H!tK%Ki3L2H!tJ%Li3M1r!s1$Mi3N1!{G$3Ni3O2H!t_%Oi3P2H!t^%Pi3Q2H!t]%Qi3R2H!tD%Ri3S1H!s1$S!$:q8!+ul,O2S=reQ!s&'!$:v+QQ;\!%@|/!$GL6f0!%6?$!%,+&HS=s!$;S'!#zJ$:!%6~%!$BB%SQ!$B7~!$B7y!+|mB!%h?$!'MIR6MQ1MQ:u!'M5~!'M5\!%%P&!xe5:y!$AH&=teQ!s&'!yP,RQ;[!$AH/2HQ3UO2Q11Q16O1S=uQ3V!$AE'!$A8%ZsQ;fQ;gQ<NQ<PQ<QQ<RQ<SQ<TQ<UQ<VQ<WQ!$,A1<CQ<EQ<FQ<GQ<HQ<IQ<JQ<KQ<LQ!$0|1<8Q<:Q<;Q<<Q<=Q<>Q<?Q<@Q<AQ!$4O2|Q;~Q<0Q<1Q<2Q<3Q<4Q<5Q<6Q!$7z2iQ;nQ;pQ;qQ;sQ;uQ;wQ;xQ;zQ!$;M1<YQ<\Q<]Q<^Q<_Q<`Q<aQ<bQ<cQ!$+71<eQ<hQ<iQ<jQ<kQ<lQ<mQ<nQ<oQ!$%=1<qQ<tQ<uQ<vQ<wQ<xQ<yQ<zQ<{Q!#~;~!#~;h!s%%!#kz$!#{''!#zA+8O3S=v!#np&!++j'^!sI-9O3S=w!#ib$!#{G5!#rl%jO2S=x!#{[2!#~S2gO2S=y!#}H'=>Q!#}/$z!#jk&!#{k'{!u&3!tt+=y!s/'3Q!tf>!t[,3!t[4YO3Q!tB6|!#oB&!s/+{!s/4!sJ=!#r`+!,#_'Z!+5c%!#r`%}!sY'!s/=!sk/7g!s`+~!sN'!s/>}!s/j!uaF!sJ~!sJ}!vbG!ur~!ur~!urE!sJ~!sJ~!sJ~!sJ~!sJ~!sJ%!#|f~!#|f~!#|fq!#|c=!#{P$8O2!#|e1=O2f9!#|b1!s^/=Bf=!#{~,6!sQ0!#}#:=C!#|x9<O2!su0!#|u1!#|rB!#zUD!#x@[!#v+W=!#zlW=S!#r13=!+~<+8OO1!#}S-ZO2S>0!&f9/!uyBM!#tA~2!#f\'SQ2o!#x9$!#wxM!#v-~!v{-!#um|8!#umB!#rqv=XQ!#u#>=VQ!#r;`!#t7OCO6!#t4YD!,3O$!y:D!#rnC!#qS~!y\$>0!~80!t^D!#qrC!#qED!#pbB!#pT7=u!#pTC!s$/!#pUR!s+$d!s+$e!s+$f!s+$g!s+$h!s+$i!s+$ji3T5__x12pB013Ti3U!s5$!t$$3!st%!#p9u!s%%!#p-6=!#p-0Q!#ow6=!#ow0Q<Z!#oO'!sS&9!$Z}'!sS$:!sS-!#oA-=!#oA$=!#oA8!#m+$1D!#k3%jf>!sm:>!sm%>!#p09=!#p0+7!#l|%!#p,0DQ1MQ7F!#nu39!+|9$!#oL3>!#o~8>!#oL-2zfJ!#nD'!#o{1=kfK!#n{,=lf!'wg'f<!#nq$!#oC1A!#p<$!'oK%=mfAO!#p52:!+AR$!#o0+!sm,!u}%D!#o`-C!s3/B!#om1@!#o`$>1!tI%!s3%2!#om'>2!#om0>1!|]%!#oma!s+J!#ove3!sb$3!sb%!#p&ZPfkfrfO!#p-=U!#p0NZa!#p60SpB!#b$~!#b$/k!s+$l!s+$m!s+$n!s+$o!s+$!/8}$!#qk$!+{U$!'9N$!/9-$u!s+$v!s+$!-W1$!%7,$!#6'$z!s+${!s+$|!s+$}!s+$~pB21!#n\%!#j$$!#j:$!#jL$!#jt$!#k-$!#k@$!#m+$!#kX$!#mR$!ur$3!ur$3!ur$3!ur$3!ur$3!ur$3!ur$3!ur$!%L[$3!ur$3!ur$3!ur$3F!s+$G!s+$!#kC$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$!#l#8!+n:-O2S>3eQ!s&'!#eU+SQ;Z!%fj+!#kV/!,%I'!#kW,Z!#kW~!#kWz!+t`B!&EG$!+t`R7]Q1MQ;5!+tL~!+tL]!%ZZ&!y-5;6!#kX&>4eQ!s&'!y%,TQ;Y!#kX+;cQ;dQ3Y!#kH2S!#kH&!#iPM!#jvu!#lDM!#m@L!#kH~!#kH~!#kHz!$U5,!$S?D!#UKf!#Rr~!$;6$l!#Rg:!$9{\!s+$!#HLG!s+$!#H-u=dQ=fQ=g!#FJ/8!$zQ$!$7M,!$1o~!$1oFQ!$0Z~!$0Z-!s+$!#?M~!#?M~!#?M~!#?Mn!+K|-O2S>5eQ!s&'!#9J+UQ;XQ!%G63!+8/%!%G6&!%G'~!%G'~!%G'@!%tY15KO2O3S>6!$KoG!sc%>6!%GAe5KO2S>!,O+'Q>7!%GA~!%GAt!+1l%O2S>8eQ!s&'!yy,VQ;W!%rd/!$3I<]!$3I+!$3F3!%hz$;>!$3F%!%GN%>O2Q;=!#Fu~!#Fuu!+YqA!&UW$!$3NR80Q1MQ;E!$3N~!$3N\!%^1&!#Ft5F!xf&S>9eQ!s&'8F!yU%!+7g4g01_SS>:!sn&4!%V$&;OQ;^O3S>;O3S><eQ><!y;$S!%Uu$>=Q>;!#XK$>=g01`YQ4Og01a`S>>Q4!-hy&8kO1S>?O1O1S>@Q2vQ4PQ2u!s/92QQ2u!#v+&S>AQ4PQ64Q8pO1g01c:S>BQ4~O1!s>-Q>B!-30'1S>C!sA0!s4?BQ5NO1Q2Q!s9'!#wL-S>Dg01d?!&&N02!/6,,3!s>4!s+$3E!-b{/>!s50!s=,FQ8sQ9Yg01eKQ2PQ4QO2Q;IO5S>GO7S>HQ!w<%IdQ>Ig01ekp,2fxQ4OQ>>Q>@Q>AQ>D!sk%Q;I!+1[$QQ4RQ4SQ4TQ>FQ67Q>FO1S>Jp!-N<$g6S>Kg01hI!-e@&!uL2!uI+3Q!u-;!xg$MQ4PQ8pQ4X!%u1%!+1U$l!s=-[!s=+4XQ4\!s40]!s40^!s40_!s40`!s40a!s4,z!s/&!u>,!/:n3!-gP5>NO1S>O!sb-K!u4,iQ5:Q8gO2!s7%g01iRS>PQ1]g01jZS>QQ>Qg01kbS>RQ8h!tG$BO1S>SO2Q>Rg01ljS>TQ8h!v}4!s%1!/V76S>UO1S>VO2!%A\%Q>QQ>TQ51Q8h!#:\$!sC$51Q!tb$Q8hO2Q>!'P%'S>W!vH-g!vV0h!s4+59!s=-j!sK0k!sK,!v60!vD2g!sY-o!sg0p!s40q!s40r!s40s!s40t!s40u!s40v!tG,j!s=-x!}m%!}j$3!s$aS>X!+:{$n2S>Yg01o8S>Z!'Me%4]Q>O!'RC$>YQ>Z!-py%4aQ>W!s=/!-rM$!s='2QQ>Y!#4r+[Q>?Q!'Sr2y!y6?!s%~!s%:!/C_d!s$%S>\!s;7]!s,%^O1!'W47!v%5!sQ$!sg-_!'WU711Q>\O1S>`!'W]7!s=8@!s\$]O!'Wb8!sY74ZQ!tN8!#[j%!sB8[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=%!'`#0!s$c!t4$]Q5H!s/&9a!s8'=!s/'<!s/'C!s/'B!sS'm!sS4C!sA,2QQ9]!#6L+a!tG5!%{v$9]O2S>bQ!'\r$!t[%5=!uw%!s=3C!s=6B!sT9B!sT9<!sT%2QQ>b!#9{-Q>a!ta&;LQ8pO2S>cQ8r!s4%Q;UQ5N!st&!s=/T!/&d+!sB4R!sB>P!sB>OQ4~!tp&c!#;m/9S>dQ8I!#Ic%2tQ8og020>S>eQ2S!+Xe$2S>fQ8rQ!s9,Q!s[$O4S>g!#Ii%fg021G!#Eg+2v!#Ej%>GQ!+YU&8Q>gO3dQ2w!t7$KQ>JO2f6f5f4f3f2Q5^Q>=Q>;!s+$!#KF+f0O3i3V1lpB013Vf1Q>Hf0O6ONQ61g022HQ8NQ8KO2S>hQ>hQ2zg0234S>iQ4Ug0249Q>dO1S>jf0!#|f$62Q8NO1S>!%^l$ug025=S>lf0g026Dg027LQ8sg028TO2Q>jO2O2Q9^O3S>mQ!+WK&f2f1O2!+WT%f!vF$nO3S>o!#b2+3M!t\%9W!&'\,>dO4S>pg02:[S>q!s@$3RNGg02;cS>rp,2fxp,1RQ!#H{$Q>KO5S>sQ!sA&f0!+UN,2<d!uT$O2O1S>tg02=fS>u!+TY$Mg02>m!sF%3S>v!sp$O!&Mt%S>wi3W1R!vu$WS>xO2Q61Q>hQ>x!s/'hQ2zQ!tq-Q!tT3!#Iy$yg02@0S>zQ!s%$!u'$:]g02A2S>{Q4ag02AoS>|!+[p+2S>}O3Q8WQ!s-%aQ>{Q4]Q>NO2S>~O3S?0!t}&Q2!+[_+f0Q8ZO2Q67!{Q%3!sC3!+[z&=JO1S?!+[}$S?2!sY0!xe'Q>lf0!|:$k!+];,DO1S?3!s_$!sB31tO1S?4!sB9AO1S?5!sB8;3O1S?6!sB/?2!sK'Z!}M$kO1S?7!#4~/!z0&?8Q!yi0N!x,%i3X2R'!x'$XS?9O2S?:f0!w|$w!w|$i!z&$jf!vC&>kQ!zz/3!zz$>n!#j;&!zl+Q>p!x`;1Q>tQ!y\0Q!tB%!t9'3!t986!t9V4!t95!t#57!t#V5!t#2!u8&!t#19!t#V8!t#3!sT@9!sT0!tS&!sT<<!sT1!sL:=Q>yQ!}:067Q7QO1!|i$aQ1`g02CGS?;Q?;Q4:!+]l&!+\]$>SO2S?<O2Q4:g02CdS?=!sH'>UO2!0K0&@O2S?!,O<$?;Q?=Q1p!sM'?>O2!sR&pQ1`!t-11]O2S??O2Q?<!{$%Q??O2S?!sw$AO3!t|$uO1S?BQ!s6':SO1S?CQ!~o%D!uw&S?E!&C{'!v&<!+cs'>MO2O1Q!#5j'Q>[O3!viB>Q>yQ!t>+!xs%ef0O1Q?E!0%r%7QQ2P!sf;?!wQ6!se%AO3Q!uW'!uO&!t4+012Hf0Q3H!$m&$!tj?!#6i1!sv$S?F!t%:!u%'u!u%>@!s},?F!t}1!tu91E!$&G$!uyE?FQ8W!tq&G!ti9:S!ti>A!sq&?G!tf'!t^72J!#d1$!uVB?GQ8a!yg&H!sj&g02DBS?IQ62!+ue$2f1O1!#9Q%62f2O1f1!#>{$x!t|$hf3f2O2!s/%1O2O3S?J!#y\%!sI+!#>]$!s/$0!$RH$!ss$3O1!sA$!%3f&?KQ?J!sB&4O1!t$$!sB&g02D`f2!tJ%f0n20!&D9&12!s-%0i3Y2b!$Ed$Yi3Z2b1!s2$!,Lx$PS?LQ!uM4?KpB113Y!s+$!,Kf$PS?Mf0Q5~Q8MQ5~Q>F!#<#%NQ>!&NS&>F!$@&&!&yC$Q?N!uU$!sV$JO2O3d!/UR$3SS?O!#6K&!su,g02EDS?P!s7%O2dO3Q>JO3S?QQ5^!#D>$!s+$!x-/!x'%p,1Rf0!#AB+?R!xE+C!}`$!x7'i3[1b!uw$[f1Q?Nf0!y#3!sw,Q?N!sx-S!sx+B!sx0Q?LQ!v:2L!v:&TQ>y!v:'L!v:3T!v:,y!v:2U!v:1LQ8QQ!v5&L!v5&yO3S?V!v5'y!v53!t|-Ef0!t{,!up,T!up4!sZ-DQ?T!uX-!}8%?@!}83!sX-FQ?T!#3z3>{Q4af0O2S?W!#CQ$!s-%a!}U8!#D',g02Eg!#D9+!tv<E!tv$0!}[,G;Q>hQ?9fFQ3_!~G;F!x-$!#Dk7F!#Dk1S?X!sF2!#DX0S?YQ>kQ?8!sI,H!#>Y6NS?ZO2S?[O2Q?OQ?QQ3OQ8KQ?N!x$4!zx,H!tv0!x%%Q?UQ?V!sd'T!xf>If0!sc3f2Q>yf0O!$&;$SQ>J!s3-3_Q?XQ?[g02GUS?\!v0,MQ8NQ8Y!zD&!s2$!zD$S?]Q>keS?^O2S?_!#K:-H3S?`Q>XQ?^O2O2O1!vQ'fBQ?^O1!#OF%!vf'2S?aO6!vb&!sp%!#HX%!{G%!s6&Q8K!sJ%!#Jy$!sI%!uQ%S?bQ?aQ8LfG!x1$f0O6i3\1!$+4$\!uT$YQ?ZQ!uO4?1!uO,?1!uO&c!uO%dO2S?e!#>h+!uJ&d!uJ5dO1Q!u:/e!u:<!tw-?2!tw%!tr%f>!&TT&i3]3Hms!s=$]!s+-S!s2:!s+&i3^4__rc!s4$^!v6$]i3_4Hinv!s4$_!'8K$n211100001012!#8}%!sF$Si3`3Hfr!s3$`!sSEa2H!#P'$a!sRC!s+$X!sL'0!sL-12M000i3b1e!u-$bi3c5Hacc!uu%ci3d4Hac!uK%di3e4Hsok!s4$ei3f3Hfb!s3$fi3g3Hv!s3%gi3h5Hpin!sk%hi3i4Hsc!$3?$ii3j3Hs!sx%j!#R#<!#8W,67g02I7O1!#8^'!|u+0!sC%JPO1!#3Z90Q?]!#QG=?c!#Q1I?3!zg-3!#8V$!sF04!sF-4!sF65!sF-5!sF66!sF-6!sF/?c!s/']Q!#Q97!#Q67!xb%O2ei3k3D!$7P%ki3l2D!$78$li3m3D!0_x$3mi3n4AmF!sM%ni3o4AmZ!s4%oi3p4AmS!s4%pi3q3R!sv&qi3r2R!sv%ri3s3R!sv&!xh%!%<h$!%<y$si3t4AmZ'!s4$ti3u4AmS!s4%uo").
Qed.
End Tail.
End FXG.
