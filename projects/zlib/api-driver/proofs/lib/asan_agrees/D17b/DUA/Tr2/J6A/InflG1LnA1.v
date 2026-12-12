(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflG1LnA1.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), G1 (              ,           ): LENGTH, part 1: the walks (                 ). LENGTH reads
   wrap (frame 400 = S + 16) and flags (t4 = S + 24), each behind its shadow check:
   - iln_nw / iln_nf: wrap = 0, or flags = 0: +0x4ac4, mode := DONE (frame 488 - 1), into DONE's code (+0x4ad8);
   - iln_skip: bits > 31: on to +0x2528 (a2 = wrap);
   - iln_head: bits <= 31: a1 = a4 = next, a5 = bits, to the loop's head (+0x24d0);
   - iln_dry: have = 0 at the head: +0x49b0, s5 := a4, s11 := ret (frame 296), next_out's shadow, to inf_leave;
   - iln_step_h / iln_step_e: one byte, back to the head (old bits <= 23) or on to +0x2528 (old bits >= 24);
   - iln_x0 / iln_xok: +0x2528 with wrap & 4 = 0, or hold = total mod 2^32 (lwu of S + 40, frame 304): +0x4abc,
     INITBITS, mode := DONE, into DONE's code;
   - iln_xbad: hold <> total mod 2^32: frame 496 := next, strm->msg := "incorrect length check" (.str.18, frame 224),
     mode := BAD, the dispatch. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.   (*            11-15 AddrAStr not ported (                 ): its d_inflate__str_18 = AddrA.d_inflate____str__18, "incorrect length check" by content *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflG1BdA1.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_InflG1LnA1 () := KReplay.lz_vm "#$?7C47Corelib4Init5Logic3notI!s?72eq00!s@,7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z4landK!sb?2!sD=8positive!sKI3!t6@1!uk88eq_ind_rI45stdpp9bitvector;definitions2bv00!t,>N02C89OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8PropExec4getrK!tPD1!u|G!sK-!u^-4True01C9!tsT2E1:SymEx2Expr2zw!y:83and!xu>2le!sB>t!sB<3po!t>92ex00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapI!upU4LibA5ExecF7mstepsF00C<!snUD17b3DUA3Tr23D6A6Segs6a8s6a_segs!yQ`mkstC=!tcbJ6A:InflG1LnA13FXG5iln_X!udn7s6a_rom!syd!tz,BdA15idn_A!v`V7CatExec6wbytes!zA=add!z#;?!s<26BvBase=Z_to_le_!t$$!}F29Datatypes3nat!#50-!sE71I!sE;4bool00!~0Y9!~0%Tac6reg_in!tT<4lis!tt?!sF%1K!tuA2C;!xda7LayoutA8amem_rng!y]g;InflA_Tab1aBia_shadow_of_rang!#4`<>pow_pos_nonnegI!#6o<!#5h<:pow!sf&C4!sJ&9micromega9SatDivModCZ_mod!sP&!sW'!s{;6modulo!swCdiv!swJ3divI!st5:ZM!s1';!sX%!wH$!#>d-!y=80K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!tg8!sp2!~o>!v>$!t[F7!si<6option02!t}I3!t:E3!x\<8B!v^&!sH6!{M-CZ!sT$Checker_sou!#FU-!#GS1!#5dB1!t:A=!t:0!sR6!{{&4find!#6WcShadowA3SHB!srk9!#6G'!#HB76!#HB$!#?Bf9!t@%Sym=!#7c+divK!#Ez;1!#5B;7div_pos!}LF3!#4v?!t1=Bdiv_lt_upper_b!y[%!t<D6!{FE5!#GK8or!#9x=3mul!vF,5Lists7ListDef6Forall02I!#?EW6!#?E$8sidecond!#@5Z!sn+c_denot!#@{b3mkEC!#BN;app!#B+cNoVals!smc2F!#C^c3F0'K!x'i1K!#M~?5Instr;branch_!sX$2K!#Pvb4expr06!snj!t^k1!vpj5!t^j:!w`T!#UXeed!~'ZMemRel<cell_read_at!#=wH!#6O<6of_na!#V><9mod_small!#<55;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!#]38!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#GE;3nat!#I~=!#Ca&0!#XB^3rdn!#DkC1!#TcRbytes_le_to_Z!#@'p6sh0_rd!#?a<add_0_r!#<}B1!#<5_9scs!#<6h=!t^%_o!|>$!#4{i3!tdc7pins_ok!#Ny<prod00I!t~i0K!t6A!#6ievv!v2c8vb_go!#?ye8f!soj7rg!so$!#E0_6region00K!slg!|ea7flat_ok!#E/<snd!t0`6sok!t/@fst!#5DJ>Riscv!sE+8store_ok!#<Q<to!#<Q?3sub!y&c>symex_!tZ'!#L;2Peano2l!#_554Znat5Nat2Z6inj_leC!#pT?;bv_unsigned!#;-A7!#>P%!#OQ?!#4bc8!{t&!|eW!#n^,6acc_in!ska<rng_acc_litZ!#S,@mo!#:k<=mod_pos!#R>$!sMAneg!sM25!#?{$PreOmega1Z;div_0_r_ext!sL>mod!sL'!wx6!#c7:3!#EWC5Psatz!#T27!sO84!#T[=3Pol!#wk>1Z!t_M2!u\N2!s{K5!sOK7!tLN!#d9F7!#Wf75False!#V;Z7!|s%F7accs_ok!sla8run_accs!#vju6ilnD_C!#3Rb4RVal!skc;entry_state!#9g;6length!vpa<symexF!#dz%!#;f^9sym!u$%01!#?=`s!ut$!#?=b!sl&!tZa!uK-!#^|`3run!#@o`reg!|O]!v3+_reg!#Dldchang!#W%Z!sn-sr_pins!uJ`5sr_i!#Caainv!vyc4s_pc!sh`9mem!#P$^!v-+_log!$88=N00!#B~@5bv_eq!sJA4BvWf!#q29x!$7M=tra!x^b6sr_get!#a;i3!#Vbp<sh_apart_sub!#:CyP_C!$15lzHdA15ihd_D".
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
Local Ltac fin := try sh_rd; try sh_sep; try sh1; try side; try symexF_acc;
                  try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).

Definition iln_A : Z := (addr! (AddrA.f_inflate + 0x23d0)).
Definition iln_H : Z := (addr! (AddrA.f_inflate + 0x2428)).
Definition iln_X : Z := (addr! (AddrA.f_inflate + 0x2480)).
Definition ilnD_C : cfg := CFG [] [] [] [idn_A] [].
Definition ilnX_C : cfg := CFG [] [] [] [iln_X] [].
Definition ilnH_C : cfg := CFG [] [] [] [iln_H] [].
Definition ilnL_C : cfg := CFG [] [] [] [pca_leave] [].
Definition ilnP_C : cfg := CFG [] [] [] [ihd_D] [].

(** the arm's head: wrap and flags *)
Section Head.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S wrap fu x bits : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H29 : getr R 28 = zw (S + 28).
  Hypothesis H22 : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis H7 : getr R 1 = zw (S + 8).
  Hypothesis H21 : getr R 26 = zw x.
  Hypothesis H19 : getr R 19 = zw bits.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hw : 0 <= wrap < 8.
  Hypothesis Hfu : 0 <= fu < 2 ^ 32.
  Hypothesis Hx : 0 <= x < 2 ^ 64.
  Hypothesis Hb : 0 <= bits < 64.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis C400 : cell s6a_segs M (FA + 384) 8 (S + 16).
  Hypothesis C16 : cell s6a_segs M (S + 16) 4 wrap.
  Hypothesis C24 : cell s6a_segs M (S + 28) 4 fu.
  Hypothesis C488 : cell s6a_segs M (FA + 472) 8 16209.
  Hypothesis WS : forall y : word, S <= bv_unsigned y < S + 7176 -> M y <> None.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    unfold SHB in H25; pose proof AmS as AmS';
    pose proof (ia_shadow_of_range (S + 8) ltac:(lia)) as R8;
    pose proof (ia_shadow_of_range (S + 16) ltac:(lia)) as R16;
    pose proof (ia_shadow_of_range (S + 28) ltac:(lia)) as R24;
    rewrite shadow_of_div in R8, R16, R24; unfold SHB in R8, R16, R24;
    pose proof AmS as AmS2; unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmS2;
    assert (D8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).

  (** wrap = 0: mode := DONE, DONE's code *)
  Lemma iln_nw : wrap = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iln_A) M s6a_rom)
                 (mkst R' (zw idn_A) (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 16208)) s6a_rom)
      /\ (forall q, reg_in q [11; 12; 13]%bv = false -> getr R' q = getr R q).
  Proof using All.
    intros ->. pre. unfold iln_A, idn_A.
    symexF s6a_segs ilnD_C 30%nat [true; false; false]
      [RVal (EVar 33%nat); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 16209)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (30, EAdd (EVar 34%nat) (ELit 2147450880)); (1, EVar 35%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^57); (35%nat, 2^48)]
      NoRegions [FA; S + 16; (S + 8) / 2 ^ 3; S + 8] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x23d0))) M s6a_rom) R' HR Hfr Hms.
    all: fin.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LNNW" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LNNW" T end; fail]|].
    fr_done Hfr.
  Qed.

  (** wrap <> 0, flags = 0: mode := DONE, DONE's code *)
  Lemma iln_nf : wrap <> 0 -> fu = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iln_A) M s6a_rom)
                 (mkst R' (zw idn_A) (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 16208)) s6a_rom)
      /\ (forall q, reg_in q [11; 12; 13]%bv = false -> getr R' q = getr R q).
  Proof using All.
    intros Hw0 ->. pre. unfold iln_A, idn_A.
    symexF s6a_segs ilnD_C 30%nat [true; true; true; false; false]
      [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 16209)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (30, EAdd (EVar 34%nat) (ELit 2147450880)); (1, EVar 35%nat);
       (28, EVar 37%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^57); (35%nat, 2^48); (36%nat, 8); (37%nat, 2^48)]
      NoRegions [FA; S + 16; (S + 8) / 2 ^ 3; S + 8; wrap; S + 28] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x23d0))) M s6a_rom) R' HR Hfr Hms.
    all: fin.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LNNF" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LNNF" T end; fail]|].
    fr_done Hfr.
  Qed.

  (** wrap <> 0, flags <> 0, bits > 31: on to +0x2528 with a2 = wrap *)
  Lemma iln_skip : wrap <> 0 -> szwrap 32 fu mod 2 ^ 64 <> 0 -> 32 <= bits ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iln_A) M s6a_rom) (mkst R' (zw iln_X) M s6a_rom)
      /\ getr R' 12 = zw wrap
      /\ (forall q, reg_in q [11; 12; 13]%bv = false -> getr R' q = getr R q).
  Proof using All.
    intros Hw0 Hf0 B32. pre. unfold iln_A, iln_X.
    symexF s6a_segs ilnX_C 30%nat [true; true; true; true; true]
      [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 38%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (28, EVar 37%nat); (19, EVar 39%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (36%nat, 8); (37%nat, 2^48); (38%nat, 2^32); (39%nat, 64)]
      NoRegions [FA; S + 16; 0; 0; wrap; S + 28; fu; bits] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x23d0))) M s6a_rom) R' HR Hfr Hms.
    all: fin.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LNSK" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LNSK" T end; fail]|].
    split; [rg HR (12%bv : reg) ltac:(first [reflexivity | (f_equal; rewrite ?szwrap32_small by lia; lia)
                                             | match goal with |- ?G => idtac "G12" G end; fail])|].
    fr_done Hfr.
  Qed.

  (** wrap <> 0, flags <> 0, bits <= 31: to the loop's head, a1 = a4 = next, a5 = bits, a2 = wrap *)
  Lemma iln_head : wrap <> 0 -> szwrap 32 fu mod 2 ^ 64 <> 0 -> bits <= 31 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iln_A) M s6a_rom) (mkst R' (zw iln_H) M s6a_rom)
      /\ getr R' 12 = zw wrap /\ getr R' 11 = zw x /\ getr R' 14 = zw x /\ getr R' 15 = zw bits
      /\ (forall q, reg_in q [11; 12; 13; 14; 15]%bv = false -> getr R' q = getr R q).
  Proof using All.
    intros Hw0 Hf0 B31. pre. unfold iln_A, iln_H.
    symexF s6a_segs ilnH_C 30%nat [true; true; true; true; false]
      [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 38%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (28, EVar 37%nat); (19, EVar 39%nat); (26, EVar 40%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (36%nat, 8); (37%nat, 2^48); (38%nat, 2^32); (39%nat, 32); (40%nat, 2^64)]
      NoRegions [FA; S + 16; 0; 0; wrap; S + 28; fu; bits; x] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x23d0))) M s6a_rom) R' HR Hfr Hms.
    all: fin.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LNHD" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LNHD" T end; fail]|].
    split; [rg HR (12%bv : reg) ltac:(first [reflexivity | (f_equal; rewrite ?szwrap32_small by lia; lia)
                                             | match goal with |- ?G => idtac "G12" G end; fail])|].
    split; [rg HR (11%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (14%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (15%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.
End Head.

(** have = 0 at the head: s5 := a4, s11 := ret, next_out's shadow, inf_leave *)
Lemma iln_dry : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA ZP x ret : Z),
  getr R 27 = zw 0 -> getr R 14 = zw x -> getr R 9 = zw FA -> getr R 21 = zw SHB -> 0 <= x < 2 ^ 64 ->
  0 < FA < 2 ^ 59 -> 0 < ZP < 2 ^ 47 -> ZP mod 8 = 0 -> 0 <= ret < 2 ^ 64 -> LayoutA.amem_rng ZP 112 ->
  shz0 s6a_segs M ZP 112 -> cell s6a_segs M (FA + 288) 8 ret ->
  cell s6a_segs M (FA + 360) 8 ((ZP + 24) / 2 ^ 3 + 2147450880) -> rng RNG FA 640 ->
  rng RNG (ZP / 2 ^ 3 + 2147450880) 14 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw iln_H) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
    /\ getr R' 26 = zw x /\ getr R' 23 = zw ret
    /\ (forall q, reg_in q [11; 26; 23]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA ZP x ret H24 H14 H9 H25 Hx HFA HZ HZa Hret AmZ Zz C296 C368 FpF FpZs.
  unfold SHB in H25. pose proof AmZ as AmZ'.
  pose proof (ia_shadow_of_range (ZP + 24) ltac:(lia)) as R24. rewrite shadow_of_div in R24. unfold SHB in R24.
  pose proof AmZ as AmZ2. unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmZ2.
  assert (DZ24 : 0 <= (ZP + 24) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  unfold iln_H, pca_leave.
  symexF s6a_segs ilnL_C 20%nat [false; true] [RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0)]
    [(27, ELit 0); (14, EVar 33%nat); (9, EVar 32%nat); (21, ELit 2147450880)]
    [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^64); (35%nat, 2^48)]
    NoRegions [FA; x; ret; (ZP + 24) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflate + 0x2428))) M s6a_rom) R' HR Hfr Hms.
  all: fin.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LNDRY" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LNDRY" T end; fail]|].
  split; [rg HR (26%bv : reg) ltac:(reflexivity)|].
  split; [rg HR (23%bv : reg) ltac:(reflexivity)|].
  fr_done Hfr.
Qed.

(** a trip: next x lies in an input range [P, P + L) with shz shadow; from the head (have <> 0). LENGTH's loop keeps
    a1 = x, a4 = x, a5 = bits (a3 = the old bits, a6 = 24) *)
Section Trip.
  Variables (M : word -> option byte) (R : bvmap 5 word) (x hold bits have b P L : Z).
  Hypothesis H11 : getr R 11 = zw x.
  Hypothesis H14 : getr R 14 = zw x.
  Hypothesis H15 : getr R 15 = zw bits.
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
    split; [rg HR (15%bv : reg) ltac:(f_equal; lia)|];
    split; [rg HR (27%bv : reg) ltac:(f_equal; rewrite ?szwrap32_small by lia; lia)|];
    split; [rg HR (26%bv : reg) ltac:(f_equal; lia)|];
    split; [rg HR (11%bv : reg) ltac:(f_equal; lia)|];
    split; [rg HR (14%bv : reg) ltac:(f_equal; lia)| fr_done Hfr].

  (** old bits <= 23: back to the head *)
  Lemma iln_step_h : bits <= 23 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iln_H) M s6a_rom) (mkst R' (zw iln_H) M s6a_rom)
      /\ getr R' 20 = zw (hold + b * 2 ^ bits) /\ getr R' 19 = zw (bits + 8) /\ getr R' 15 = zw (bits + 8)
      /\ getr R' 27 = zw (have - 1) /\ getr R' 26 = zw (x + 1) /\ getr R' 11 = zw (x + 1) /\ getr R' 14 = zw (x + 1)
      /\ (forall q, reg_in q [11; 13; 14; 15; 16; 19; 26; 27; 20]%bv = false -> getr R' q = getr R q).
  Proof using All.
    intros Hb23. pre. unfold iln_H.
    pose proof (Z.pow_le_mono_r 2 bits 23 ltac:(lia) ltac:(lia)) as P23.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF s6a_segs ilnH_C 30%nat [true; false; true] [RVal (ELit 0); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (14, EVar 32%nat); (15, EVar 34%nat); (26, EVar 32%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^23); (34%nat, 32); (35%nat, 2^31); (36%nat, 256)]
        NoRegions [x; hold; bits; have; b] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x2428))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LNH0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LNH0" T end; fail]|].
      post HR Hfr.
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF s6a_segs ilnH_C 30%nat [true; true; true; true] [RVal (EVar 37%nat); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (14, EVar 32%nat); (15, EVar 34%nat); (26, EVar 32%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^23); (34%nat, 32); (35%nat, 2^31); (36%nat, 256); (37%nat, 8)]
        NoRegions [x; hold; bits; have; b; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x2428))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LNH1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LNH1" T end; fail]|].
      post HR Hfr.
  Qed.

  (** old bits >= 24: on past the loop to +0x2528 *)
  Lemma iln_step_e : 24 <= bits ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iln_H) M s6a_rom) (mkst R' (zw iln_X) M s6a_rom)
      /\ getr R' 20 = zw (hold + b * 2 ^ bits) /\ getr R' 19 = zw (bits + 8) /\ getr R' 15 = zw (bits + 8)
      /\ getr R' 27 = zw (have - 1) /\ getr R' 26 = zw (x + 1) /\ getr R' 11 = zw (x + 1) /\ getr R' 14 = zw (x + 1)
      /\ (forall q, reg_in q [11; 13; 14; 15; 16; 19; 26; 27; 20]%bv = false -> getr R' q = getr R q).
  Proof using All.
    intros Hb24. pre. unfold iln_H, iln_X.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF s6a_segs ilnX_C 30%nat [true; false; false] [RVal (ELit 0); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (14, EVar 32%nat); (15, EVar 34%nat); (26, EVar 32%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^31); (34%nat, 32); (35%nat, 2^31); (36%nat, 256)]
        NoRegions [x; hold; bits; have; b] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x2428))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LNE0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LNE0" T end; fail]|].
      post HR Hfr.
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF s6a_segs ilnX_C 30%nat [true; true; true; false] [RVal (EVar 37%nat); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (14, EVar 32%nat); (15, EVar 34%nat); (26, EVar 32%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^31); (34%nat, 32); (35%nat, 2^31); (36%nat, 256); (37%nat, 8)]
        NoRegions [x; hold; bits; have; b; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x2428))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LNE1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LNE1" T end; fail]|].
      post HR Hfr.
  Qed.
End Trip.

(** past the loop (+0x2528) *)
Section X.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ZP wrap hold tot x : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H12 : getr R 12 = zw wrap.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H21 : getr R 26 = zw x.
  Hypothesis H22 : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis H7 : getr R 1 = zw (S + 8).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis HZa : ZP mod 8 = 0.
  Hypothesis Hw : 0 <= wrap < 8.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Ht : 0 <= tot < 2 ^ 32.
  Hypothesis Hx : 0 <= x < 2 ^ 64.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 640 <= ZP.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis Zz : shz0 s6a_segs M ZP 112.
  Hypothesis C304 : cell s6a_segs M (FA + 296) 8 (S + 48).
  Hypothesis C40 : cell s6a_segs M (S + 48) 4 tot.
  Hypothesis C224 : cell s6a_segs M (FA + 224) 8 (ZP + 48).
  Hypothesis C488 : cell s6a_segs M (FA + 472) 8 16209.
  Hypothesis WF : forall y : word, FA + 496 <= bv_unsigned y < FA + 504 -> M y <> None.
  Hypothesis WS : forall y : word, S <= bv_unsigned y < S + 7176 -> M y <> None.
  Hypothesis WZ : forall y : word, ZP + 48 <= bv_unsigned y < ZP + 56 -> M y <> None.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpZ : rng RNG ZP 112.
  Hypothesis FpZs : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Local Ltac pre :=
    unfold SHB in H25; pose proof AmS as AmS'; pose proof AmZ as AmZ';
    pose proof (ia_shadow_of_range (S + 8) ltac:(lia)) as R8;
    pose proof (ia_shadow_of_range (S + 48) ltac:(lia)) as R40;
    pose proof (ia_shadow_of_range (ZP + 48) ltac:(lia)) as R48;
    rewrite shadow_of_div in R8, R40, R48; unfold SHB in R8, R40, R48;
    pose proof AmS as AmS2; unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmS2;
    pose proof AmZ as AmZ2; unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmZ2;
    assert (D8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (DZ48 : 0 <= (ZP + 48) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).

  (** wrap & 4 = 0: INITBITS, mode := DONE, DONE's code *)
  Lemma iln_x0 : Z.land wrap 4 = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iln_X) M s6a_rom)
                 (mkst R' (zw idn_A) (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 16208)) s6a_rom)
      /\ getr R' 20 = zw 0 /\ getr R' 19 = zw 0
      /\ (forall q, reg_in q [11; 12; 19; 20]%bv = false -> getr R' q = getr R q).
  Proof using All.
    intros W4. pre. unfold iln_X, idn_A.
    symexF s6a_segs ilnD_C 30%nat [false; false] [RVal (ELit 0); RVal (ELit 16209)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (12, EVar 33%nat); (30, EAdd (EVar 34%nat) (ELit 2147450880));
       (1, EVar 35%nat)]
      [(32%nat, 2^59); (33%nat, 8); (34%nat, 2^57); (35%nat, 2^48)]
      NoRegions [FA; wrap; (S + 8) / 2 ^ 3; S + 8] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x2480))) M s6a_rom) R' HR Hfr Hms.
    all: fin.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LNX0" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LNX0" T end; fail]|].
    split; [rg HR (20%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (19%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.

  (** wrap & 4 <> 0, hold = total mod 2^32: INITBITS, mode := DONE, DONE's code *)
  Lemma iln_xok : Z.land wrap 4 <> 0 -> hold = tot ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iln_X) M s6a_rom)
                 (mkst R' (zw idn_A) (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 16208)) s6a_rom)
      /\ getr R' 20 = zw 0 /\ getr R' 19 = zw 0
      /\ (forall q, reg_in q [11; 12; 19; 20]%bv = false -> getr R' q = getr R q).
  Proof using All.
    ltac2:(KReplay.run1z (kr_t_InflG1LnA1 ()) [] "#,tep%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000S10g000IS11g000cS12g001Ap,4wrapg001_S13g002=S14Q14g002bS15O1O1S16O1S17O2g003GS18O3O1Q11Q12p,4holdp,3totO3g003eS19!s@$3totQ12Q!tC$4CS1:g004fS1;Q!t2$!s%'!t+$<O1S1=O1S1>O1S1?O1S1@O1S1Ag005DS1Bp,1Rg006ES1CQ1;g006hS1D!si$!tv&EO1S1FQ13!t%'!s7$GO1S1HO1S1Ig007MS1JO3S1KO2S1Lg007iS1Mf0O1!u6$8mS1Ng009HS1OQ18f1O2S1Pg009dS1Qf1g00:@S1R!t5'!tJ&S!s6$!u-$TO2S1UO2!vO$:]S1Vg00;7Q1FQ1AO2S1WQ1WQ!t4$;cS1Xg00<kS1Yp,3RNGg00>?S1Zp,2fxp,1RQ1Mg00?@O1p,!s1$@YS1[O5Q!sJ&f0!sH%AlO1g00CAS1\p,1M!s<%DCS1]p,!tn&!w,$^O2S1_O1S1`g00D`g00E]S1aQ!s%'g00F<S1b!uP%cO1S1dO1S1e!vy-!s%%D!s+1!s%/!v6&fO1S1gO1S1hO1S1iO1!s$/S1j!s,%kO2S1lO3S1mQ1[O5O4Q1N!yz$AQ1Bf0Q1KO2Q1MQ18O1O3!sC3CQ!xf&!tJ%!yi$n!t$%oQ!x^%p!sf1:Q1FO1S1q!z^%F[S1rg00G;S1sf0g00HBS1tQ1q!t'1!yh$uO1!s{$Q!sG3!v3+!us&vO1S1wO1S1x!tT&y!sZ'p!s/'Kg00HbS1zQ1qO1O3!s$&2g00IBS1{O3S1|!uc,2f1O2Q!{u%!zZ%}O3S1~pB1000i201qpB1120O2O2S20O2i212R'pB0121O2S21i222Hh!sL$2i233H26!s3$3i24!~,%B0124!tB'LQ1M!~?&1O3S22!wC$OQ18!s<&2S23Q1Q!~P'UO2S24O2p,3AmSg00IbS25!zA+!yR2!s%2fO1S26O1S27!va$28!y?&29!yJ+2:O2S2;!t-$ZQ25p,2ZPQ13Q28O1S2<O2S2=g00K3S2>Q1_g00LVS2?Q!tP&!wf+2@O2S2AQ1QQ18Q1SO2S2B!uQ%Q2@O2!s?'RQ1S!s7$S2CO2S2D!w3%!s+%S2E!sY&!sg%Fg00M>S2Gg00MZS2H!sc%f1O3pB0!wj$52Ha!w&$5S2IQ2FQ2G!tD'!t-$J!t-+!sI$Kg00N>S2Lp,2FA!u9$>O1S2MO2S2!wQ+2FAO2S2O!sp'!sD$P!s4%g00NoS2Q!sg%!sA%RO2S2S!u@1TQ!vD,4Q!}h$2UO1S2VO2S2WQ!v<,V!v<3!sH$XO2!sw1Y!uT&!u|&V!u|,!uv'Z!uv1!sh/!sF$[g00OOS2\!yW$!v>%]!uj'!w8%^Q2J!u^+P@S2_!sR-`!ta3a!uZ&!u|%bQ2BQ2P!uB1!s@$c!s_3d!uB1M!uB5e!uB1c!uB3fQ!zC0DQ1uO1S2gO1S2!w2$iO2S2j!w,-i!w,3!sH$k!ti3l!ti1i!ti5m!ti1k!ti3n!ti326!|1%oO1S2pO2S2q!tf-p!tf3!sH$r!tf3s!tf1p!tf5t!tf1r!tf3uQ2L!#3A'=O1S2vO2S2wQ2^!sZ'vO2!s1'Q!xg%!sI$xO2S2y!t^1z!u\'TO2S2{!uG,1T!uG,U!u<3|!u<01T!u<5}!u<0!sh0!sF$~!u<$2ZPQ1^O2S30!}k+ZPO2S31!s`'^!uB0!sW,2O2S33!te034Q2\!sJ%!{P$35Q31!{p+Q2_!sB/6!uJ237Q2\Q1_!sE&8!tN'_O2S39!sl/!sK,:O2S3;!sm1<Q12Q1zg00P]S3=O1g00QIS3>Q!s3'iS3?Q12f1O2S3@g00RGS3AQ12!sE$ReS3Bg00SIS3C!s;'T4S3Dg00TSS3EQ3Eg00U3S3Fg00USS3GQ!sQ&Q3DQ!sG$Q!sB$V7S3H!sB;[S3IQ12g00WFS3J!u,$8O2S3Kg00WiS3Lg00XPS3M!sA$5O2S3NO4g00Y3S3OO7S3PQ!t,9Q!t$$Q3NQ!sk$YSS3Q!s7$!t4%SO2S3RQ1;Q2hO1O3S3SO4Q!sy%TO7S3Ug00Z6S3VQ3EO1Q!uV9!tJBKg00ZXS3Wg00[?S3X!t`'!tR%!yZ$YO3S3Z!tJ+[!syBZQ3LQ!u@&!u5%U!u5%\!si&O7O8g00[b!sl,FO2S3]g00\Df0f2g00]6S3^Q1rg00]PS3!yv$`Q11!s9%^0f0f2O2Q3_O3dg00^\!w`%f1O3O4S3ai264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!}O$9!sr$N!~6%f0O2S3bQ1Qf0Q2kO2S3cO2S3d!#@\'Q1]f1!vJ&eO2S3fQ1QQ3eQ2XO2!~009f0p,1Sp,2H!xL$gi2:7__arith!tV$:i2;8__sat489!s8$;i2<!s8&90!s8$<i2=!s8'1!s8$=i2>!s8'2!s8$>i2?!s8'3!s8$?i2@!s8'4!s8$@i2A!s8'5!s8$Ai2B!s8'6!s8$Bi2C!s8'7!s8$Ci2D!s8'8!s8$Di2E!s8'!u&%Ei2F!s8%50!u&%Fi2G!s8'!u&%Gi2H!s8'!u&%Hi2I!s8'!u&%Ii2J!s8'!u&%Ji2K!s8'!u&%Ki2L!s8'!u&%LO!#E?%g00_;S3hg00`GS3iQ1_O1S3j!#7X$3j!#9y%!#E2+gO1S3kO1S3lO1S3mO2S3nO2O2Q2>Q!#L{,!sT%wO1O1S3oO1S3pO2S3q!#8s%!s_%r!#8s+3m!#8s'3n!#6O2!#;103m!#8s33!#;10!sh0!sF$uQ2AQ2EQ2IQ2KQ2NQ2TQ2WQ2YQ2ZQ2[Q2]Q2aQ2bQ2dQ2eQ2fQ2jQ2lQ2mQ2nQ2qQ2sQ2tQ2uQ2wQ2zQ2{Q2|Q2}Q2~Q30Q34Q35Q37Q38Q!#7^&Q3=O1Q!#7T%Q3@Q!#7@%Q3B!~y9UQ!#4U`Q3WQ!#4K1!w;%vO3S3w!#4K'x!soBwQ3LQ!#48/Q3]Q3a!yP$!yV%!{N%8!~h%S3y!s^$!~L3!tK%zO2S3{!yd$z!~L6S3|Q3g!su$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$Li2M!{y'!uC%Mi2N!s8'!}k%N!|3'Q3hQ3iQ3qO1S3}!|%&}Q!{^12ZP!uh&~Q3rQ3sQ3tQ!z6~!z673yQ3|f0!t[$p,2HZO!#3=$!vx~!vx5!s+$M!s+$!v`4~O1S40!v`%40!v`&g00aYS41!y[$j!#9N&OQ3hf!sQ%f!sP'i2O1z!z3$OS42f2Q1]Q3:!#Y/3!s%DD!s%@!#Y=1!s$ES43!s,%4O2S45g00b5S46Q1_O1O6!ux,45!up&5!uF$S47O2Q!un&}Q!uG'2_Q3q!#DE$48Q!sz%9Q46!z>$!su09!su&9!su&:!su+40!su0~!su&;!su&<!su$~!su2<!su&<!w4&!#Vb$Q!#Uc+=g00cQS4=Q3;!{j$:!#8m3uO1S4>O1S4?O1S4@O2S4AO2S4Bg00clS4C!#Fr$!{}0!|=0!|1%!{}^2\!ug,D!#8_&~O2!#HG+4;O2S4E!#9Z/4F!|^02\!wK,!#9L'qO2S4H!sn-8!#:G14I!}?%p-0!#8RY!#8G9Pg00dMS4J!sE7f3O6S4KO7S4L!#99+[!#7]Bi2P4__p!#CU$P!u%'NQ3bf1O2S4MQ3f!#7P-!s+$Pf0Q1!#Op%kO2!#C0+3S4N!t+$!#3r}S4O!s/$!#3u;!yl~4DQ!y924GQ!x^'!xX3g00e1S4P!wq&!xb'!#=UB!#J10!#_1'O3S4Q!#=T&4R!xD;Q2Df!#Dx$!wI~S4S!s/$!wI<S4TO4g00eOS4U!~J&4AQ4T!wbC?Q1SQ!#37$V!#DE+4!#a`+4A!||3W!#DE/4@!#DE34X!#DE/!sh0!sF$Y!xp1!y65!y&]p-0!~e[g00f;S4Z!#3%N4K!yvB!#DG02:O2S4[O3S4\Q3W!s<&!#8l$]!#D$'!t;<!#4684O6S4^!tVA!t=&S!#E4+7!#4b+!#S:Cg00f_S4_!sp$Q!|=04?!|8%`O3S4a!t,'!#5ZA!#5R$i2Q4__p2!s4$Q!x#+g00gBS4bQ1Nf!#\3$]f0!vX&c!vJ$O2Q1Nf2Q1OQ4cQ2kO2!s:%QQ3eg00g\S4d!{g%O2S4e!#Fx0!#6N$!s+$Qf!#]K$!#@Vp!s%5!sk8?!#@[2fO1!s$aS4g!#ge$Q2^p,1SfHO!#QQ$!#E^~!#E^?i2R!#IR&!#T,$Ri2S!s8&1!#63$S!#un&3;Q4BO2Q4=Q4EQ1QQ4;!x/&hQ4C!#?B$!#4{A4VQ4WQ4XQ4Y!#9k|!#?K[!#>d-x!|0IS4i!t=&4MQ3{!{,5S4j!#>X%2ZP!#>Y%!#KK'!#WP$!xk~!xkA!s+$R!s+$S!x#N!#;0B!s}/S4kO4Q4U!y4&4AQ4k!y:O!#9{~!#9{YQ!#9v~Q2<O2S4lO3S4mQ3WQ!#9kF!#9PBm!#9PZwQ3LQ!#9&Q!#8z1Q!#8u3!uW$n!#8u3n!#8u0zQ!#8eD4g!#o2%Q31!s0$!#6N~!#6NH!s+$!{b&!#66&4EQ4hO2g00h9S4og00hZS4pg00ibS4qQ1Y!$01%jh!$35%kl!zX$tQ12!#|l%!s1%4wra!$'I$2Q3:!s/&1_!s8'q!sN'!$%I$z!xF$!$'b'3O3S4rg00lIS4sO3g00mPS4tg00nSS4uO4S4vO3S4wg00oWS4xQ3_g010_S4yg011Qg012YS4zQ!$1+,!s%peO1S4{O1S4|O1S4}O1S4~O1S50O1S51O1S52O1S53O1S54O1S55O1S56O1S57O1S58O1S59O1S5:O1S5;O1S5<O1S5=O1S5>O1S5?O1S5@O1S5AO1S5BO1S5CO1S5DO1S5EO1S5FO1S5GO1S5HO1S5Ig013aS5JQ17O1O2S5KQ5J!$1J$4S5LQ1tQ4pg014iS5MQ4zQ!sc%N!$,P6n!#>N/5OQ4~Q!vp/!tA%PO1S5QO1S5RO1S5SO4S5T!t6%Q5Mg0161Q5!$+L%5UQ44!sd$bO1!tg/V!sW&!x7'79!sD'!sL/W!s}+Q5SQ18Q1e!t_&!tJ%XO1S5YO4S5Z!sv,1{Q4yQ5YQ!s@%[!sj,4zQ!u4%\!td:]!sl4!tb5^!tb-!vd12o!vZ,_Q4~!s\$!#~|$!$7:$5`O1S5aO4S5bQ1zQ4pO1O3S5cO3S5dO3S5eO3S5fO3S5gO3S5hO3S5iO3S5jf?Q10!$>a$g017kS5kQ4vQ5KO2Q!s1&!tr&2S5lO3O1eQ!}v+!sE$LO4eQ4o!uV$wQ5TQ5ig018oS5m!sM'1]!~1%5OO2S5nQ4~Q3qQ3qp,4C304Q19!~&'2!tY%Q3qf0O3!#`l$!#B>~!#B>J!#;|B!#9I@g01:9S5oQ!#k?'!#9L@!u~,1]f0!#gp$5pQ5pO3!#um-O!#rx$!#B&~!#B&MQ!x/$RQ1SQ4dQ1^g01:`S5qQ!#4}$rO2S5sO2S5tO2g01;@S5uQ3qQ5tg01;cS5vQ1NQ4HQ1!sp$5tO2S5w!#g[$!s<+!t--!#y7$5xO2S5yO2S5z!s~$<NS5{Q4HQ5w!s+$zg01=7S5|Q4HQ4HQ3^p-0Q4HO2O3g01=]S5}!w0$!#VY$2f0i2T1x!wO$T!s9%!|&%>BS5~Q1Qf1f0O2O1i2U1y!sM$U!sS%S60!{=%Q3^!{&%O2Q5tQ5yg01>`S61!t6'!s%/R!tB$!t='!s19R!sS&!s~$g01?FS62!tg+?iS63Q1R!tg&4O2i2V1m!sc$Vi2W1n!s1$WS64Q1SQ1S!tn&1SO2S65Q5sQ5xQ!tl84d!tlE!sJ$!tl+Q!tg'Q63Q4d!tb,!t]%!tX'6!x/%!tX'^O2S67Q5r!yN%@MS68g01A2S69!t\,5qQ5q!tT:69!sr&5qf0O1!t>&TS6:Q4~Q1^Q67O<OBOBS6;O<O6!#3[~!#3[3!#]f$!zi$6<!#]f+5x!#]f'5y!#]f16=!#]f/5x!#]f36>!#]f/!sh0!sF$?!#4{Z!#z1[!#yCH!#ZF'@O3S6@!#yQK!s]$dQ1NQ!#y9'!$N{$!#GX-!#y6~!#y6;!s+$!#5k5i2X!#VV&!#7Q$Xi2Y!s8'!#w4$YO4O3O6O8Q1VQ3>Q1:Q1;Q1<!#>/%6AQ6AQ1NQ11g01AQS6BQ6AO1S6Cg01B3S6D!#<S'MQ1]!#=J&NO2S6E!#<_$6FO1S6GQ4~O4g01C3Q6Af0O2S6HO3!#>9'CUS6If0O1!si'!~|$JO3O2i2Z2bs!wK$ZO2!#>>2T!#>>0VQ5hg01DRS6K!sM&!#m8$:Q3qp,2Zs!#X~~!#X~~!#X~3!$&`EN!#kq&6L!#YSI6M!#YS+1P!#YS56NQ!#pl~!#pl$!s+$!#X<H6!#C#~!#C#M!x92!#q#U4[!#B|A!#7S%2:O2!#pl~!#pl$!s+$!wIJP!$,<A!|b~!|bf!#\4=TO7S6Q!}%I!#md%!#lu,3lO1O3S6R!#ZlP!#{D&f1Q3cO2S6S!#Zh%1!#l_$6T!$8c2!#{V-!$RN'!#{V-6U!t6$!yE~!yEOV!#Mi~!#Mij!$:UVN!xp$!$:<'6W!#`{G!$:<+!#NUENQ1Of0Q5pO2S6XQ1QQ5pQ4c!#?n%!#NZ~!#NZ[O:Q1VQ!#?1,Q6CQ!#>w9UO2S6Y!#xK$6ZO1S6[!#Wx&O4Q!#>p+Q!#>k&lO3S6\!#H>%!#>]5V!#>]0WQ5g!#Il&8O!#RE&5l!so$eS6]!se2W!se1ZQ5f!#V,0!uO@f1O1Q1e!u07!$op&!u0,!s-$OQ!#W]+3qQ1e!sN%!s++C40Q!$pE3!s5+!#W[~!#W[~!#W[5NQ5o!#@N+!#WVIf0!ux%!{n'!$hZ$!sQ$!#WL~!#WLN!w~'!#VG,5q!#e]$6^O2S6_O2S6`O2Q5u!sR&6`Q!#WC$!$j\-6`O2S6a!#WF$!$ju/!#WI-7O2S6bO2S6cO2S6dO2Q5{Q23Q6a!s+$dQ5|Q23Q23!#W?%23O2O3Q!#W:2!#RO&QQ60!zP/!|Y%!$lM'6eQ6`Q6cQ!#Vj^!#U}'65Q6_Q6b!#Ur_!#UA'67Q6^Q17Q68Q!#U+K:Q1eQ17!#38&!vm$fO<S6gOBOB!#Tw|?!uv$bO2!#T\+!s4$!#D/$6!$hA1!#TY/6b!#TY2!#TV/6!$h;1!#wl~!#wl2!#wUZN!$9E3>O1O3!#<U'hO7S6i!#C++!tLP6LQ4^!#wE-!sM<6hO7O8!#w9X!#w6$Qf0Q2cO2O2S6jQ1NQ1Pf3!$Jv'18f!#w1$f2!sL&!xS/!#w8724Q23!}G'2HtfUO!$Xu$!#5E~!#5EK!s+$X!s+$!#Vf,]Q3q!$e&$6kg01EgS6l!$QF$6mO6!#>iE6J!se&nO1S6o!#<O9!#?8&YO2S6p!#<W-!#>a2Z!#=z0[Q5eQ6e!ss'pQ6pO3!sZ3[!sZ1]Q5dQ!#Vo31_!#Vo$6OQ6PQ!#Fu~!#Fu~!#FuJ!$gX'6q!$;DE!#FuX1]f0!#f,%rO2S6sQ1QQ6r!#G#~!#G#~!#G#5\O2S6t!#G#%uO1S6v!#G#2!#Fm>]!zV1^Q5cQ!#FS3^!sK1!#w['Q!#v15_O2S6wQ4~Q5`Q5`p,4C488!#G&%5`!wc$!#Gj$`!#ET~!#ETV!#Z0_J!uJ%O2S6xQ5oQ6x!#Z;C!u}&Q5`O3!#Z>~!#Z>RQ2Q!te$tO2Q5u!s1%!#E$%!#l&%!u]$yQ1!sN+S6z!#:5$!s<,yO2S6{!#Do$6yQ6z!s+${Q5|!s/$y!#Do%6y!#DoC!vB%!#p>&`!#tT&Q!#p$~!#p$96<Q6=Q6>Q!#nl>!y^C!$iW[!yj-!sS?6xQ3LQ!#nh,!zA=!ww-!#nZ$!zF~!zFT!s+$!#>M3!#>,DEQ5_O2O1S6|Q4~!#>&>aO2!#>#>bO4eg01FHS6}!#5S$O2O6!s$3g01FiS6~!s`-!$/A%LQ5jO3O4S70eQ70g01H0!#6C%!sH&b!s/'!$/u'!$0J&!$1#+!$1J&!$1}+!$2T&!$36+L!$/n+!s$3S71f0O4Q!to071O4S72eQ72Q4=Q!%<?%B!%C\$!%>t'nO1S73Q1JO3O2S74Q1M!%7u$!%@w1!s]2DQ1GO1S75O1S76!se+7Q1MQ44O1O3S78!sf5yO2S79!t2$4wra!$23$7:!t7=3kO1S7;!t/+<!t/$5!s^%=!to>5!%A]%O2S7>Q1`O3S7?Q1NQ22Q2GO2S7@O2S7AO2S7BO2S7CO2p,2H9Q4=Q78Q7Cp,3H25!s5$:Q7Bp,3H1!vh$7=Q7A!sD$!s5%?Q7@p,2H7Q4=!t,%f?Q1JO4!s$,!tw,!w$$Q6E!v~1!vW%!$4K'44O1S7DO2!sL29!sL-I!sD4<!sD+g01I>Q5\Q7DO2S7E!sQ4>!so,4zQ5QO1S7FO2S7G!xf2L!t|$!wn$!vU$!s$,S7HeQ7Heg01JFQ4v!wF%tg01KNS7I!#wh$KnS7JO2S7Kg01M6S7LQ12Q7JQ73Q5NO4Q1tQ7KQ!s=,6Q7D!s=51xQ5I!sT6;Q7E!sT6!xm&7F!sB6IQ5YO4Q1zQ7K!$B417MO3S7NeQ7N!|?$NQ2O!$OY$FAQ2rO2S7O!#NW%!%A/'!{+%2S7P!sP$!$C`%^O2S7QO2S7R!sU&!$mg5DQ27O1S7SO1S7TO2S7UO2S7VO2S7W!s]'9Q1QQ1_!s]&3!t9$XO2S7YO2S7Z!sM&!$3R'!sB%[O2S7\!sB&!#[N-2cO2S7]O2S7^!{l&_O2S7`O2S7aO2S7b!$Uo$2OQ7!#C8~!#C8L6MQ6Nf0Q7O!wN$p,3HFAO3S7cpB!$S{~!$S{m!uu/!vSN!#u@~!#u@H!#YwP2o!#Yw-7dO7S7e!#Y9'7d!#u@T!#Xj$r!#3t$fQ1Qf1!%C+2!#u<32FAO2!yA2!$0M~!$0MQO4Q4=Q7RQ7b!s/$PQ7Q!$,S~!$,S~!#_$BK!#_$,!$,BK7h!xp+!#^>%0O2S7i!%Vx$!$,S67jf0Q7!#6{&p,2Hw!$_x~!$_x}!$%=~!$%=s!~{FY!~k+k!xy-7k!~hZ1^!$\E%!%A`%!~e87P!xw~!xw`!~Y&WQ7aQ!%,9$7V!y3~!y3~!y3A!$/7@]!%<t/4]O3S7l!#RQ&4KO7S7m!#3<S!#39/44!#aI$44O2S7nO!%Oe$7o!#3D7f0Q47Q3:fP!#3:~!#3:_!#rW$!#DP$p!#rZ+7!%V4+7!%V427q!#r]/7!%V447r!#r`/7!%V427s!#4Z~!#4Z~!#4ZX4`!#Y@,!$ACG!#A637S!#A6,!#59Y4A!#59+!wZ2!zo,3;Q3:fM!zo~!zoT!s+$!#Ze'Q4=Q7ZQ7`Q4=Q39Q7Y!#5>M!%4rB!tE/S7t!%MF&pO2S7u!%MF,!%a\+7!%g@27v!%MF0!%aQ47w!|,1!%g@27x!#7`~!#7`~!#B|$Q!%,jM!$?e0o!#Yq$y!{NW6SQ!%W{$!vn2!{A&Q!$?8~!$?8R!s+$!{81\Q7_Q4=Q4HQ7[!#R{~!#R{K4iQ4j!$MQ~!$MQT7zQ7uQ7vQ7wQ!|4~!|4~!|4UwQ3LQ!{y`z!{y~!{y~7^Q2GQ4=Q23Q7]!{y~!{yM7hQ7jf0Q24!$@M%V!#Os~!#Osq!v//!vM6!{v~!{vH!$5e+6h!{LQj!#Z[%c!#@a9!$3w/!#Ns~!#NsU!#l85!#WA%g01MVS7{Q4vQ5GO2S7|!#?[$7|!#]M%!sT/Q!sO&HO2S7!%^d%7}!#R4'!sO5PO2S7~!sO&~Q7U!sO;QO2S8!%[|%80Q7X!sO;RO2S81!sO&1!sO>XO2S8!%1:%8!$90&!#lo283eQ83eg01NZ!#uh%7I!$A>$O2S84Q7L!$AL%5GQ2r!#kS$!s=0HQ1^O4S85!s@4PQ7U!sW6QQ7X!s=6R!s=9XQ2c!#lZ$84O1S86!#l]/87O2S88eQ88Q1JQ2GeQ2Geg01OcQ4vQ86O2S89eQ89Q4=g01PlS8:!#v^-Lg01R4S8;Q1rg01S:S8<Q5NQ5!%F$03l!%$z'8=O3S8>Q1{O4S8?O4S8@Q1NQ!s~2Q!sy$Q8<Q!%+C%3Q1DQ!%_'%8AO3S8B!sj&CO4S8D!sjA!%+=$7O3S8E!s]&FO4S8G!s]A\Q44Q!t<%H!s]&IO4S8J!s]@7F!t<,K!s]&LO4S8M!s]>KQ3_O4S8NO4S8O!#nX$8PO2S8!{A$!zu$S!#nX$!$,t%nO!&$:$!$3Y%8=O2Q1UO2!#?W~!#?W~!#Qa$!$kOP!%>p05OO2O3S8T!#?mV4M!vw&1]f1!sq%!#?t6!#q'~!#q'q!xX~!xXf!#p#,!xXA!xR18=O2O3Q3W!$1p,!xUO7f!|C%f1!|@,!xU7!#p?~!#p?T!#:;'6F!~T'Q6E!u8,O2eg01T@S8UQ4vQ8>O2eQ1rp-0g01UES8V!#3n&?O3g01UbS8W!#46+g01VfS8X!sK-S8YO4Q!su&YO2n010!s#$20101eQ8@eQ4=Q8DQ8S!#4C+!%n-$!tm$48Q8A!#4A~!#4A~!#4A-!#ec,!#4AE!#fH'!#rKI8Z!zW'o!#4--!%J2$!#rI58[f0Q4:Q48fQ!#rB~!#rB~!#rB~!#rB~!#rB27lQ3LQ!$t6+7!#5$XA!#5$YS8\!#dl0Q7n!&#X&!#5:'A!#5:;S8]!%PK%4!}n%!yi~!yiX!#5N/Z!#5N+Y!uL,O2e!#4R&B!#5I'Q!#5D+CO3Q!#5?-Q!#5:+CO3S8^!#5:+^!#5:5D!#5:$GQ8R!$n]0NQ7i!t]&3qQ17!t]&S8_!$A]%O!#^d%8_Q7z!#[I~!#[I~!#[IP!{<%w!&@B&7O2S8`O3S8a!#=D\!$}:&Q3z!w+,!#[j~!#[jeO4Q6kQ!$_[$!z}+!#H{'Q6J!u@,!z}-E!z}7F!z}=FO3S8b!z},b!z}6G!z}%JQ8Q!#=9,5!tY+3:!#=9~!#=9TQ8ZQ!#:~$7Q3:fR!#:~~!#:~~!#:~zQ8\Q!#7[-5O2!vF~!vFY!#7[/u!{\,t!#7[7H!{\7I!{\=IO3S8c!{\,c!{\6J!{\%MQ8P!#7[%1_!#7[21_!#4O%d!#7^%eO2S8f!#7a+39Q8eQ7t!#7a~!#7a~!#7aVZQ!#7V$g!#7V/S8h!#7YYe!#;_-i!#7\~!#7\eS8jO4!y1'8O2S8kQ6l!&Kr$8l!#7r-1]Q7G!sJ&m!{G+7G!#7}-S8n!{J+K!{J7L!{J=LO3S8o!{J,o!{J6M!{J%OQ2G!{J38f!ty-!{J$pQ1!&T^$1WCS8!$ZY'!&v3$g01XCg01XcQ17!uL$O1S8rO4Q3_O3!#KK$!{{'!$Md$8eO!t7%!s~&Q!sy-`!$s<$3_O3S8s!#9L~!#9LM!#J1X!%R6D[Q8h!%QVOfQ8i!#@M0!%QN~!%QNS!yi$pQ8!%NI~!%NIKQ!$gFC!#T:D8!$4@&!$fX;8p!$fH~!$fHRg01Y@!|Z+_Q1eQ7tQ8jQ5vg01ZOS8t!%m^'1e!#4%%!$`7&!~I$uQ5}!#li%8tQ5qQ1Og01Zi!s],!sU&!%0H%!s4%O2!%0^%6fO<!xk~!xk~!xk0J!uR0S8v!x{Ju!%N}~!%N}S8wO4Q1A!#7t&_g01[KS8xQ1@f0O2S8yO!#tK$y!#:U%6^O2S8zO2O2p,2WSf1g01\5!sg+Q!sb%!v1${O2S8|!se${Q8zO2S8}!#7}%!s<+d!#:h$~Q5{Q8|Q8}!sB,!#;n%!$t0,7O1S90O2S91O2Q5~Q8|O1!$t^@8{Q8{!zH&8{O2Q8zQ91!%:C9]!%:CE]!sS&!%hA41]!%hA8!u<$_!{t'_O2Q6^Q90Q6g!%9=$f0O4Q8~!#:e~!#:eO!#:h3g01\\S9!um%?Q12f2O2f!|?+O4!$KHv3ZQ3WQ!&py%!'5Y%2S9!$C?&!scA93Q3LQ8g!#^s5!%/K[!tIP4!&bULi2[4__x!yI%[!wH'!|]$6r!$YE$Qf1Q1]Q6r!#7$$9!&1B&Q1Of1!%9/+6T!#fN7[f0!}L&I!%Up$fG!#O3~!#O3Ri2\3Hx!%1i$\O2i2]3Hx!|}%]i2^2!s2&^O8O4O4Q8kQ!#GQ&8n!#DQ:MQ8mO1S95Q!#E</e!#G51KO4!#G\4N!#G\<NO3S96!#G\'96!#G\5Oe!$-H1g01]!#|}-!$'E$!sx$O2S97Q8?Q1tQ97Q8C!s/'F!s/'I!s/'L!s/'NQ1zQ97!$oz198O4S99eQ99Q4oQ7I!s%$JQ12O2S9:Q69O2S9;Q9;Q7IQ!s7$p-0f0!sM+p-0f1g01^CS9<!'>c$Q7LQ1AQ69!%4T-f1O2!%y{$f!%x>%_1si2`1kn200112U00012112_12`i2a1a!s?&a!s?'U12W!xA$aS9=Q7L!t]%Q7L!tX%!$'a$O4Q4~O4S9>!uo$;!sN7UQ44O!&-t'O4S9?!sS=SQ18O4Q1eO4S9@!sN=\!s{4A!sS=NQ5_!tx+B!sN<7F!tK/C!x0$;O1S9DO3S9EO3S9FO3S9GO3S9HO3S9Ig01_HS9J!wQ%!'7;+!&Lc1H!&4N/9KQ!&-a$5rp,3FpF!%0w&!z$$L!#BT~!#BT~!#BT+!#BD$!$c7'!#BD;!#F2-^!%jP~!%jPU9M!#Qg~!#Qgj!#;m[!$/?'!#[UF8TQ3Y!#tF$!#t_19KO2S9NO3S9O!#=\,!#RcB!#;Z$!%D[%5OO2S9P!#Y5'9!'5@$!sC%!t/%QO!%Dj/2FA!%Dk~!%DkU!#734!%|=%O2S9ReQ!s&'4oQ9;Q9=Q9?Q9HQ!#3?&Q1]Q2`!$e:$9SQ13Q29O1S9TQ49!&>,+q!#5E'1S9Up,4FpSs!#3B%9UO2S9V!#3B~!#3B~!#3B28v!#3BN!#OE&!#3G~!#3GTWg01`SS9Xp!'EY'9Y!&AB'Q2CQ18O3S9ZO1S9[!s<%!'-O$]Q!&`W$2`O2!'@X'!sf$\O2O!'>:%S9]g01a4S9^!sG-_Q2D!#a'+9\!#O~$9\!sE$!#EL&S9`g01a[S9a!sa-bQ1Q!td&2S9c!sl$!s7$!sl%OQ9\!#aK$!sl+dg01bBS9e!sl-fQ9Z!uX'`!uX$!sT'gg01bhS9h!sT-i!sT,9\p,1S!sU,j!sf$2!tD$2Q9X!&ux'9kQ!vM'Q3q!vL,48!vL$!sN,l!vK/mQ9^!sA,n!vE1l!vE&l!vE2oQ9a!s[,pQ!v40l!v4&l!v42qQ9e!s[,r!uX,48!v-0sQ9h!sN,t!v$-lQ3q!sN,u!s_$!s=$!v#%!'Be&9v!v#,1_!v#,3:!v#%!sN+w!v#/xQ9^!sA,y!v#1w!v#&w!v#2zQ9a!s[,{!v#1w!v#&w!v#2|Q9e!s[,}!uW,3:!v#0~Q9h!sN+:0!v#-wQ1_!sN+:1!s_$!s=%!y$%!&|g%:2!y$-~!y$-;!y$&!sN'3!v#-:4!y$$!sA'5!v#0:3!v#%:3!v#1:6!y$$!s['7!v#0!s[%OQ:3!v#1:8!y$$!s['9!y$-;!v#/::!y$$!sN';!sN,:3Q3~!sN,<!s_$!s=$!v#$!'IU,:=!v%+!'JS%!y++6!#3S%!sR,>!v,/?Q9^!sC/@!v/1>!v/&>!v/2AQ9a!s]/B!v11>!v1&>!v12CQ9e!s]/D!y4-6!v30EQ9h!sP/F!v5->!&]A$!sR+G!sc$2!t=$!v7,1^O2S:H!#6y+1^!#6y$:I!'i3+!vJ,1^!'MH'!s`%JO2Q32!vJ/K!vJ+!sH%LQ!$p&$!#@F$NQ33Q1QQ3!&EN$!uk,M!vJ+!s]%!'Ef$!t[$!#AJ$!s4$3!$6s%32!vR2O!vR+!se%PQ:I!v$'J!vR0Q!vR+!sP%R!sP,32!vR2S!sc$2!t=$!vR%!'S>&:T!#:L,v!vQ&U!vQ,!#:I+vQ!'Y_&!s^$VO2Q2x!vO/WQ!#:D&!sG$X!vN&!'T_$NQ2y!yF$x!s7$!ug,YQ!#:?&!s\$Z!sK$v!vM/2v!t7$Q1OQ2x!vM2[Q!#:7&!sd$\Q:U!vL'V!vL0]Q!#:2&!sO$^!sO,2x!#:2/:_!sa$2!t:$!yv&!'_'&:`!vK-M!vK&a!yv-FA!vL'M!yv%!s`+bO2Q2R!vM/c!yv%!sH+d!vN'M!vN&S!us$R!s7$!uh,e!yv%!s]+f!sL$M!vO0M!t9$!vO$R!vO2g!yv%!se+hQ:a!vP'b!vP0i!yv%!sP+j!sP,2R!#Hn$!sR+k!sc$2!t=$!#xS07pQ7qQ7rQ7s!$oL/!#F6/!#E^-!$fN:!#F6-!#E|+!%r9$!%r?,!s%AtQ3=g01cNS:lg01d:S:m!%MM$dcS:n!s1%eL!s-&m!#cq&:og01fKS:pQ12Q55O2S:qO3S:rQ!sf$Q!s?&3O2S:s!s:12O2S:tQ!t'$Q:o!s=&1cO2O3S:u!#[{$g01g4S:vQ!t]'g`S:w!s1%hI!sW$!~B$x!se'b!se%y!t:16O2S:z!s:'t!s/'!tI150O2S:{O3!sb01dO2Q!tA$Q!t4,!#KP%2O3O3S:|!#]y&g01i2S:}O!uR$~!vu%Q:l!sw'!v4+{!t104~O2Q!uh'Q!uc'Q!u;,!u0+q!u04sO3Q!tO,Q!tJ&;0!tJ&!s/+!t\,~!sA3!sJ~!sJ~!sJ~!sJ~!sJ~!sJa!#Ql$!#f--!s$~!s$<S;!#S?+!#r&$!s+5!#r<$9O2f;!#r<+f4!s2-!sP'!s8&f6!s`0:!s`1O4O4f1!sH05O2f3!sj27!sH0;O2f8!sj1O4S;2!#skC!s=8g01i^S;3!#]eUJQ12!#9}$;4Q5oQ3K!#\w&6!$:QI!#tk$!'@N%2S;5!sm$X!ur$_Q12Q;4!sK&2g!$Sf$!sX%6O2S;6!%9[,S;!#tp,!uuOQ!up^vO2S;8!up_EO2S;9!uk48!sF&4>!uk/!t=$:!uk0;!ukZ4R!#x>`K!#yq,=O2S;<!#cZG;<Q3LQ!'Ez'!u:%=!x#~!x#34Q!wt2S;>!$B<N;9Q3vO3!ww34QQ93O3Q;<O3S;?!wg+!wd~!wdKgO2S;@!wdI@!wd4!wa[!vsJ!{a54QQ3NO3Q;@!%Dp/!tTA!'4/Q!'Ej8=O6!xpG!vu&fO2S;AQ4lO3S;BQ!'4GH!#3ZE4!wv$CQ3WQ;A!w|'!u$:>O6!$'@0!v<~?!v<I;9Q4[O3S;D!v1g!u~&9!u~B@!u~a!tP@!xI$;5!|NH!uy&5Q9NO3S;E!x30!tn~!v@-!sSAD!t`~!t`+D!vPN!vB&9!t`L!stA:!#8'/!sra6!sr:!{,V7l!#we+93!%[1$;F!yiOFQ8v!#xS-7l!#xS&TO2!#6#+7O8!s$3S;G!s1'!$UTE[i2b4__x!&9`$bi2c4__x4!s4$ci2d4__x5!s4$di2e4__x6!s4$ei2f4__x7!s4$fi2g4__x!t$%gi2h4__x!t0%hi2i5__x1!$3z$ii2j!s5$!'b;$j!s+$!&IV%i2k4__p!tZ%ki2l4__p!tZ%l!#V_P:ag01jBS;H!#Xh$!#X~$f3!#[\'f;O2f4!#[M,;IQ:UQ!sV26!#_Z'!sV$7!sV/J!#f1-f;O2Q1Qf;!#f/0;KQ9Z!s{+S;L!#dB&]f!%TU&!#gX%f5O2f<O2S;M!t1'!t-0!'kG$f<!t-0Q!sw'f:!so,6O2f=!tw,!'ET%A!sn$]f<Q2<O2!'EQ+Q1OQ4gf<O2fB!s9$!sU%!'j;$]f;Q2:!sU6;O2fE!sU+!sP$>!t#$f:O!$tr&:Q9KO2f>!sM1?!sM%=!sM+=!&q6$?!st4:!v/%!u-+!st-!uj%@Q18!&4g&f?!s3&N!s}+44O2S;N!st%!s3%O!su'Q;O!$MZ-]Q;N!|g%!vy+!s+SS;P!sG>!$>u'!s+$b!s+$c!s+$d!s+$e!s+$f!s+$g!s+$!+I]$i!s+$j!$_]$!s+$Q!s+$k!s+$l!'[a%!+&8$!wo$2kO2!+<Q&!'yo%!x^$!s>$31fDfKfmft!s@$fJp,1SfCp,2FAfnfufIfPfrfsfyfzp+01Dp+01Ep,3DZF!s+$Sp,2DSp,3HSap,4HFAaOLS;QpB!#~G~!#~G6i2m2r!#5&$mi2n2q!s2%ni2o3H4!&Tb$oi2p3H4!'L}$pi2q3H4!$C&$qi2r3H4!''9$ri2s3H4!$-a$si2t2r!sf%ti2u2q!s2%ui2v3H4!$%%$vi2w3H3!'[t$wi2x3H3!'~U$xi2y3H3!#6e$yi2z3H3!th%zi2{2r!tZ%{i2|2q!s2%|i2}3H3!t4%}i2~3H3!s@%~i303H3!u$$30i313H3!u$$31i323H3!u$$32i332r!sL%3i342q!s2%4i353H3!u$$35i363H2!u$$36i373H2!u$$37i383H!#8g$38i393H2!tN$39i3:2r!t@%:i3;2q!s2%;i3<3H2!t4%<i3=3H2!t4%=i3>3H1!t4%>i3?3H1!t4%?i3@3H1!t4%@i3A2r!u4%Ai3B2q!s2%Bi3C3H1!vN$3Ci3D3H1!v6$3Di3E3H1!tf%Ei3F3H1!tN%Fi3G3H!'0]$3Gi3H2r!tZ%Hi3I2q!s2%Ii3J3H!'`Z$3Ji3K2H!te%Ki3L2H!t?%Li3M2H!t>%Mi3N2H!t=%Ni3O1r!s1$!%et$0i3P2H!tM%Pi3Q2H!v6%Qi3R2H!tX%Ri3S2H!t?%Si3T1!{/$3T!$4'8!&qI,O2S;ReQ!s&'!$40+@Q9G!%$Y/!$E$6f0!&p-%O!$f{%S;S!$4e'!#3'%!&om$Q6^p,3Fp!'>;&6^O2S;TQ8w!$<7~!$<7~FQ!&xmB!%$^$!&XvR6X!#9%%5p!$m?$!&Xj~!&Xjg!%$S&!z$6!&`k$O2S;UeQ!s&'!y{,AQ9F!$;,+9SQ9TQ45!$:r'!$:e+9VQ9WQ9YQ9]Q9_Q9`Q9bQ9dQ9fQ9gQ9iQ!$2o2vQ9xQ9yQ9zQ9{Q9|Q9}Q9~Q:0Q!$,?1:2Q:4Q:5Q:6Q:7Q:8Q:9Q::Q:;Q!$&h2kQ9mQ9nQ9oQ9pQ9qQ9rQ9sQ9tQ!$1<1:=Q:?Q:@Q:AQ:BQ:CQ:DQ:EQ:FQ!$$S1:HQ:KQ:LQ:MQ:NQ:OQ:PQ:QQ:RQ!#}Q1:TQ:WQ:XQ:YQ:ZQ:[Q:\Q:]Q:^Q!#zW1:`Q:cQ:dQ:eQ:fQ:gQ:hQ:iQ:jQ!#wU~!#wUn!#jD,!#hBD!#emD!#cJD!#aX\!#`jSY!#`j$!#`Q6!#M_P!s+$b!s+$c!s+$!+ee$e!s+$!%$0$g!s+$h!s+$i!s+$!#Lm/!s+$k!s+$!#L]Q;IQ;JQ;KQ!#K$01^O2Q!#Jo,!#Ez~!#Ez:Q!#DM~!#DM:!s+$m!s+$n!s+$o!s+$!+Q2$q!s+$r!s+$s!s+$!+Q;$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~pB21!#BE%!#Bp%!s+$!#Bd%!s+$!#?<$!#?N$!#BH%!s+$!#A`$!v8$3!v8$3!v8$3!v8$3!v8$3!v8$3!v8$3!v8$3!v8$3!v8$3!v8$3!v8$3!v8$3!v8$3!#?V$!v8$3!v8$3!v8$3!v8$3M!s+$N!s+$!#@c%!s2$P!s+$!wv$3R!s+$S!s+$!#@F9v!#@F0VeQ!s&'!#9I+BQ9EQ!$Yi09KQ!&ix%!$YH&9LQ!$Tp~!$Tp~!$TpI!$T815_O2O3S;W!#[YNW!$U-'!$Tm]_O2S;X!#Rf+X!#3'$!$Tc~!$Tc{|!$Tc&;YeQ!s&'!z9,CQ9D!%03+!#G05!$}@$!#G0'!#F}~!#F}~!#F}&!&xuA!%8,$!#F}SsQ1OQ94!#Fu~!#Fuh!$o'&!y?595!#Fu'ZeQ!s&'6}!y?%!&i&0g01j_S;[!sj&!$mr$9;Q9>Q9IO3S;\O3S;]eQ;]Q3^Q3>!$hD$;^Q;\!#]0$;^g01keQ1Yg01llS;_Q5EQ3!'zA$r!s/61{!s/-zQ1r!$/>+S;`Q1tQ6BQ7JO1g01nFS;aQ5SO1!s>-Q;a!'qM'1S;b!sA3Y!sT2!sG4aO1Q1z!s9'!$0e-S;cg01oK!$jF,D!s/-!+8I'D!s>4!$jd/!s$7S;dQ7MQ87g020WQ12Q4rO2Q98O5S;eO7S;fQ!w4%gdQ;gg0217p,2fxQ1YQ!vs%;`Q;c!sk%Q98p,1RQ4rQ4sQ4tQ4uQ;dQ1MQ;dO1S;h!$ts$[g022B!'v1&4!s%7!u>2!s>'75!uGEiO1S;jQ1tQ7JQ4z!%10%!s4$7F!s=-c!s=+4zQ1d!s40e!s4/4{!s40|!s40}!s40~!s4+5N!s=,51!s=,JQ1kO1S;k!s7'S!sN-4!ss/55!s406!s407!s408!s409!t<08!s4:7D!sY-=!sg0>!s40?!s40@!s40A!s40B!s40C!s40D!tG,E!s=-FO!{[$!{X$3!s$aS;lQ1tg023KS;mg024Q!%x[&eQ;k!%|v$;mO1O3S;nQ1aQ5X!tc%!%~h11!+C+R!s%~Q!+C3JS;o!sIEp!s;7q!s,%rO1!&$P'!&%F713Q!sR$!&%K613Q;pO1S;s!&%S7!s=8X!s\$o!sx71b!wK6!tp$!u--t!s^6!#Xr%!sB8c!s=9d!s=9e!s=84{!s=9|!s=9}!s=9~!s=850!s=9!uE952!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=%!&2>0!s$c!t4$;Q8>!s/'B!s/'E!s/'H!s/'K!s/-zQ8;!#5{$u!ss/z!%1S%8;O2O1Q;uQ1tQ7IQ9;Q7JO2S;vQ7L!s4%Q9BQ5a!u^%!s=0A!+5s+!sB4@!&zv%!s=2?!sY>>Q5SO!#7}$v!#96/9S;wQ71!#Dm%3^Q7Ig025WS;xQ3>!',Z$2S;yQ7LQ!s9,Q!s[$O4S;z!#Ds%yg026`!#@y+3_!#@|%;eQ!'-J&8Q;zO3dQ3!'7c$AQ;hO2f6f5f4f3f2Q19Q;^Q;\!s+$!#FP+f0O3i3U1lpB013Uf1Q;ff0O6ONQ1VQ!,Kk+27aS;{Q4vg028fQ;wO1S;|f0!#|U%qQ11Q1rQ!,G]$29jg02;2Q7Mg02<:O2Q;|!#}C${O3S;}Q!,F%&pB113O!t0%==!%7',;wO4S;~Q1X!s;$!$|Y$!,L},!#CJ'O5S<0!,Lt/!''A&2>A!tv$O2O1S<1g02?CS<2!'&A$Mg02@J!sF%3S<3!,K6%!#~4$S<4i3V1R!v2$VS<5O2!v+&<5!v5/!tl0!tT3;iO1S<6Q!,L:+20!#qA%1S<7O2S<8f0!s{$4Q1NQ!v|$Q;|f!'+g&qQ;}!vu$AQ1Bf3!%?P$}!#`N&!vX+Q!vD2!tV-1Q<1Q!uR0Q!tB$!t9+3!t986!t9V4!t95!t#57!t#V5!t#2!u8%!t#29!t#V8!t#3!sT@9!sT0!ve&!sT<<!sT1!sL:=Q<6Q!,TU'Q8kO1Q1lO3S<9!s`&S<:!%LG+!sk;!'3H';jO2O1Q!{I+Q;nO!tRC>Q<6Q!t>+!v\%ef0O1Q<:!+x2%8kQ12!sf;?!u:0!#yj$l!tD+!u1$Of0Q1_!%DC%!tT>!|7+g02AMS<;Q1:!sw%:!'kr$!'5c$:f2O1f1!#4%$!to%xf3f2O!s/&1O2O3S<<!#i]%!sI+!,S:$!s/$0O2!sc&:f3O1!sA$!$71&<=Q<<!sB&4O1!t$$!sB&g02Akf2!tJ%f0n20!%E2&12!s-%0i3W2b!~C$3Wi3X2b1!s2$X!v#$WS<>Q!uM4<=!zl$W!s+$XpB1!sO$?f0Q1@Q1CQ1@Q;d!,V7$<@Q;h!#};%;d!$4j&!%JZ$Q<@O!s1';hO2O3d!+Tk$3TS<A!|9'!su,g02BOS<B!s7%O2dO3Q;hO3S<CQ19!#97$!sY$!#7#8f0!#6~,D!x7+A!x70i3Y1b!uw$Yf1Q<@f0!xq2!#7x-<@!sx-E!sx+@!sx0Q<>Q!v:2i!v:&FQ<6!v:'i!v:3F!v:+<6!v:2G!v:1iQ1JQ!v5&i!v5%<6O3S<H!v5&<6!v53!t|-Cf0!t{,!up,F!up4!sZ-BQ<F!{c0C2Q1WQ<7fCQ4=!|A;C!v611!'B_+fC!,^f1S<I!sF3!,^F/S<JQ1qQ!,\O-E!#6O520S<KO2S<LO2Q<AQ<CQ4!sV$<@!v04!y$,E!tv0!v1%Q<GQ<H!sd'F!vn>F!vn62Q<6f0O!#pP$TQ;h!s3-4=Q<IQ<Lg02CLS<M!uh,!'Eg$I!xL'FQ1I!xL%1qeS<NO2S<O!#>{-CjS<PQ;lQ<NO2O2O1!vN'f?Q<NO!%dk$A!vc+2S<QO6!v_&!sp%!v{%!yL&!s6&!s1$1Q1A!#>b$!sI%!uN%S<RQ<QQ1BfD!x-$f0O6i3Z1!#rF$Z!uQ$JQ<KQ!uL5o!uL-o!uL-SO2S<T!#8o+!uG&S!uG5SO1Q!u7/T!u7<!tt/p!tt%!to%f;!$gr&i3[3Hms!s=$[!w_%!s25i3\4__rc!s4$\!uy$[i3]4Hinv!s4$!%`;%n211100001012!#6m%!sF$Ti3^3Hfr!s3$^!sSE_2H!#CW$_!sRCpB0121!sL'0!sL-12T000i3`1e!u-$`i3a5Hacc!uc%ai3b4Hac!uK%bi3c4Hsok!s4$ci3d3Hfb!s3$di3e3Hv!s3%ei3f5Hpin!sk%fi3g4Hsc!#w+$gi3h3Hs!sx%hQ21ei3i4DZ4!#y'$ii3j2D!s2%ji3k4AmZ!#yi$ki3l4AmS!s4%li3m3R!s[&mi3n3R!$?f$3ni3o2R!s?%o!sE%!s>%!s8%i3p4AmZ'!s4$pi3q4AmS!s4%q!vF$!#FP$3!,rb%f0p,3H26p,2HhO8!wB'r2W!}t%ro").
Qed.

  (** hold <> total mod 2^32: frame 496 := next, strm->msg := "incorrect length check", mode := BAD, the dispatch *)
  Lemma iln_xbad : Z.land wrap 4 <> 0 -> hold <> tot ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iln_X) M s6a_rom)
                 (mkst R' (zw ihd_D)
                    (wbytes (wbytes (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 x))
                                    (zw (ZP + 48)) (Z_to_le_bytes 8 AddrA.d_inflate____str__18))
                            (zw (S + 8)) (Z_to_le_bytes 4 16209)) s6a_rom)
      /\ (forall q, reg_in q [11; 12]%bv = false -> getr R' q = getr R q).
  Proof using All.
    ltac2:(KReplay.run1z (kr_t_InflG1LnA1 ()) [] "#1%+p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000S10g000IS11g000cS12g001Ap,4wrapg001_S13g002=S14Q14g002bS15O1O1S16O1S17O2g003GS18O3O1Q10Q11Q12p,4holdp,3totO3O1p,3AmSg00IbS19p,1SQ13Q!s}$!t$%6hS1:!s7+!s%-:!s%$!tC&;O1S1<O1S1=O1S1>O1S1?O1S1@!sF%AO1!s$%S1BO2S1C!tF$ZQ19p,2ZP!tB$!sV$DO2S1Eg00K3S1Fg00DCS1G!tf/!uV$HO1S1IO2S1Jg00LVS1K!sF'!t`&L!s6$!tp,MO2S1Ng009dS1OQ18Q1LO2S1Pg009HS1Q!s9$MO2Q!sD$g00:@S1RQ1L!s<$S1SO2S1TpB1000!s+%S1UQ!s^&!sq$Vg00M>S1Wg00MZS1X!sc%f1O3pB0000i202HapB0120S1YQ1VQ1W!si'!t-$Z!t-+!sI$[g00N>S1\p,2FA!w`-!uv$]O1S1^O1S1_O2S1`!sp%!sQ$O2S1a!t$'!sD$b!s4%g00NoS1c!sw&!sA$dO2S1e!uP1fQ1KQ!vc&!x[+!xT$gO1S1hO1S1iO1S1jO2S1kQ1P!t<'j!va'Q!v\&!sH$lO2!t/1m!ut'!vD%j!vD,!v>'n!v>1!sh/!sF$og00OOS1p!y4%!v^$q!uz'!s5%rQ1Z!un+P@S1s!sR-t!ta3u!uj'!v4$v!uJ$b!uB1!s@$w!s_3x!uB1_!uB5y!uB1w!uB3z!w5-:!s%-!{6,{O1S1|O1S1}O1S1~O1S20O2S21!wB,20!wB2!sH%2!t~223!t~020!t~424!t~0!sh0!sF$5!t~4<!tu$26O1S27O2S28!tf-7!tf3!sH$9!tf3:!tf17!tf5;!tf19!tf3<Q1\!#33']O1S2=O2S2>Q1r!sZ'=O2!wM'c!sQ$!sI%?O2S2@!t^1A!{k1^O1S2BO1S2CO2S2D!uW-C!uW3!sH$E!uW3F!uW1C!uW5G!uW1E!uW3H!uW$2ZPQ1IO2S2I!~S+ZPO2S2J!uR'!sD$K!u`-!sZ,LO2S2M!th1NQ1p!sJ&SO2S2OQ2J!|K+Q1s!sB/P!uM3QQ1pQ1J!sE&R!s['JO2S2S!sl/!sK,TO2S2U!sm1VQ12g00HbS2Wg00P]S2XO1g00QIS2YQ!s3'iS2ZQ12f1O2S2[g00RGS2\Q12!sE$ReS2]g00SIS2^!s;'T4S2_g00TSS2`Q2`g00U3S2ag00USS2bQ!sQ&Q2_Q!sG$Q!sB$V7S2c!sB;[S2d!u#%WFS2eQ12Q18O2S2fg00WiS2gg00XPS2h!sA$5O2S2iO4g00Y3S2jO7S2kQ!t,9Q!t$$Q2iQ!sk$YSS2l!s7$!t4%!x-$mg004fS2nQ1~O1O3S2oO4Q!s~%pO7S2qg00Z6S2rQ2`O1Q!u[9!tOBfg00ZXS2sg00[?S2t!te'!tW%!yd$uO3S2v!tJ+w!syBvQ2gQ!uE&mQ2nQ1i!u5%x!si&O7O8g00[!t~-aO2S2yg00\Df0f2g00]6S2zg00F[S2{g00]PS2|O2S2}Q11Q!s9$^0f0f2O2Q2|O3dg00^\!wj%f1O3O4S2~i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!}a$4!xi%8mS30!~X%f0O2S31Q1Of0Q22O2S3!s'$3Q30!{g'Gf1!vT%34O2S35Q1OQ34Q1lO!#6`04f0p,1Sp,2HSO2S36i257__arith!t[$5i268__sat489!s8$6i27!s8&90!s8$7i28!s8'1!s8$8i29!s8'2!s8$9i2:!s8'3!s8$:i2;!s8'4!s8$;i2<!s8'5!s8$<i2=!s8'6!s8$=i2>!s8'7!s8$>i2?!s8'8!s8$?i2@!s8'!u&%@i2A!s8%50!u&%Ai2B!s8'!u&%Bi2C!s8'!u&%Ci2D!s8'!u&%Di2E!s8'!u&%Ei2F!s8'!u&%Fi2G!s8'!u&%GO2!wa%g00_;S37g00`GS38Q1JO1S39!#7z$39!#>;&!#B\'gO1S3:O1S3;O1S3<O2S3=O2O2Q1FQ!#F+0!#GU-!#=`$3>O1S3?O1S3@O1S3AO1S3BO2S3C!#9e%!sw%!#9U,3<!#9U'3=!#6{13E!#9J/3<!#9J33F!#9J/!sh0!sF$GQ1NQ1UQ1YQ1[Q1`Q1fQ1kQ1mQ1nQ1oQ1qQ1uQ1vQ1xQ1yQ1zQ21Q23Q24Q25Q28Q2:Q2;Q2<Q2>Q2AQ2DQ2FQ2GQ2HQ2IQ2NQ2OQ2QQ2RQ2V!~W$WQ2XO1Q!#7{%Q2[Q!#7g%Q2]!#3C8qQ!#4w`Q2sQ!#4m1!w;%HO3S3I!#4m&3J!soA3IQ2gQ!#4Z/Q2yQ2~!yh$!zp%!zd%3!#3,$S3K!s^$!~d3!tK%LO2S3M!y|$L!~d6S3NQ3!zk%!{'%!s2%!|o%!|c%!|W%:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$Gi2H!|9'!t:%Hi2I!s8'!tF%I!|K'Q37Q38Q3CO1S3O!|A&OQ!{v12ZP!uh&PQ3DQ3EQ3FQ!z6~!z673KQ3Nf0!t[$p,2HZO2S3Q!uC$!v{~!v{5!s+$H!s+$!vc4PO1S3R!vc&R!vc&g00aYS3S!y^$9!s+$!sZ&f!#If$f0!sP&i2J1z!z6$JS3Tf2Q1GQ2T!#493!s%D:!s%ChO1S3U!#U&&!s$KS3V!s,%WO2S3Xg00b5S3YQ1JO1O6!v$-X!ux&X!uN$S3ZO2Q!uv&OQ!uO'1sQ3C!#D|$3[Q!sz%\Q3Y!zI$!su0\!su&\!su&]!su,R!su0!#F_%3^!su&_!su$P!su2_!su&_!su&`O2!#Y<$Q!#W}+Eg00cQS3aQ2UQ1O!wL$!#9;1|O1S3bO1S3cO1S3dO2S3eO2S3fg00clS3g!#GT$!|30!|K0!|?%!|3^1p!uj,h!#8m&PO2S3i!#I++3^O2S3j!#9k0k!|o01p!wQ,l!s]'CO2S3m!sn-[!#:X2n!}P%p-0!#8cY!#8X9kg00dMS3o!sE7f3O6S3pO7S3!#9J,w!#7nBi2K4__p!#D'$K!u%&30Q31f1O2S3rQ35!#7a-!s+$Kf0Q1O!#Ps$2O2S3s!#C\+3S3!#E-$!#4'}S3u!s/$!#4-;!yr~3hQ!y<23lQ!xa'!x[3g00e1S3v!wt&!xe'!#=iB!#Jg1!#BA&O3S3w!#=h'x!xG;Q1Tf!#EL$!wI~S3y!s/$!wI<S3zO4g00eOS3{!~P&3eQ3z!wbC!#DY$dO2S3|!#DY,d!#DY+e!}#3}!#DY0d!#DY4~!#DY0e!#DY140!xp0!y66!y&]p-0!~h[g00f;S41!#3+N3p!yvB!#RJ1BO2S42O3S43Q2s!#Dq&WO2S44!#D<'!t;<!#4984O6S45!tVA!t=&o!#EH+7!#4e+!#SpCg00f_S46!t{$w!|=03c!|8$47O3S48!t,'!#5]A!#5U$i2L4__p2!s4$L!x#+g00gBS49Q30f1!yY$Gf0!vX&:!vJ$O2Q30f2Q1QQ4:Q22O!s$$!#Rd$g00g\S4;!{g%O2S4<!#G40!#6Q$!s+$Lf!#Gs$!#@gs!s%2!sk72B!#@d14=O1!s$aS4>!#i$$Q1rp,1SfHO!#Q}$!#Eo~!#Eo?i2M!#If&!t:%Mi2N!s8&1!#63$NO5O4Q30Q2UQ3fO2Q3aQ3j!x:$^!x/&?Q3g!#?H$!#4{A3|Q3}Q3~Q40!#9k|!#?N[!#>g,3J!|0IS4@!#>b&rQ3M!{,5S4A!#>[%2ZP!#>\$4B!#Kb,3S4!wo%!xq~!xqA!s+$M!s+$NS4D!x0N!#;9B!t$1EO4Q3{!y=&3eQ4E!t9N!#:+~!#:+ZQ!#:#~Q1DO2S4FO3S4GQ2sQ!#9tE!#9YCG!#9YY!#X\$!#93Q!#9'1Q!#8~3!uW$H!#8~3H!#8~0LQ!#8nD4>!#o~%Q2J!s0$!#6W~!#6WH!s+$!{b&!#6?&3jQ4?O2g00h9S4Ig00hZS4Jg00ibS4Kg00<kS4Lp,1Mg00jhp,1Rg00kl!#p>%BS4MQ12!#}i$!s1&4wrap!s3%Q2T!s/&1J!s/&3C!sN'3tot!sZ+hold!sH'P!s<'1xQ2W!xp$O3!s$3S4Ng00lIS4OO3g00mPS4Pg00nSS4QO4S4RO3S4Sg00oWS4TQ2|g010_S4Ug011Qg012YS4Vg00E]S4WQ!s%~WQ4Wg00F<S4X!#<b$YO1S4ZO1S4[O1S4\O1S4]O1S4^O1S4_O1S4`O1S4aO1S4bO1S4cO1S4dO1S4eO1S4fO1S4gO1S4hO1S4iO1S4jO1S4kO1S4lO1S4mO1S4nO1S4oO1S4pO1S4qO1S4rO1S4sO1S4tO1S4uO1S4vO1S4wO1S4xO1S4yg013aS4zQ17O1O2S4{Q4zQ18O1O4S4|Q4MQ4Jg014iS4}Q4VQ!sc%~!#AN0:!s+'6O1S50O1S5!#?a-52Q4_!sc$!vF+xO1S53O1S54O1S55O1S56O4S57!tA%Q4}g0161S58Q56!$/E$59Q3!sd%XO1!tu-5:!sZ'!xl&79!sD'!sL/;!t$+!sx$8Q4[!tb&!tM%<O1S5=O4S5>!sv/Q4U!sM'!sH$?O1S5@Q!sP%A!sz,!v2&@O1S5B!uf,!sV%CO1S5DO4S5E!tT-8Q5D!uQ&F!uQ:G!sU&!u4'g02DnS5Hg01S:S5IQ4VQ!vf%JQ3W!$%b%!#^B%5KO3S5LQ5I!t6$8Q1IO3S5!t>$N!s~'HQ!sH%4~Q5B!xD03UO1S5O!x2'PO3S5QO2S5R!u9-J!u-:S!va+g00IBS5T!vf$!w\5U!tW-QQ!tk%V!vt4!#G?'6!yk,W!w'$z!$+N&!zK4!u1'!zG/XO1S5YO4S5ZQ2WQ4JO1O3S5[O3S5\O3S5]O3S5^O3S5_O3S5`O3S5aO3S5bO3S5cO3S5dO3S5eO3S5fO3S5gO3S5hf=!$:^'g017kS5iQ4RQ4{O2Q!s1&!uj&2S5jO3O1eQ4KQ!#6p$!sE$|O4eQ4I!un$SQ57Q5gg018oS5k!sM'1G!#6~$52O2S5lQ4_Q3CQ3Cp,4C304g003eS5m!#6|%12!t^%Q3Cf0O!#;f$J!#GK~!#GKJ!#A$B!#>M@g01:9S5nQ!#p`'!#p+A5o!v%,1Gf0!#m<$5pQ5pO3!#ok%5q!#{T$O!sg%!#=Q~!#=QKQ1c!x5$RQ1LQ4;Q1!uq$`S5rQ4_O1S5sO2S5tO2S5uO2g01;@S5vQ3CQ5ug01;cS5wQ30Q3mQ1O!s=%O2S5x!#m#$!s<+!t--!#~v$5yO2S5zO2S5{!s~$<NS5|Q3mQ5x!s+${g01=7S5}Q3mQ3mQ2zp-0Q3mO2O3g01=]S5~!w3$!#[l$2f0i2O1x!wU$O!s9%!|5%>BS60Q1Of1f0O2O1i2P1y!sM$P!sS%S61!{H%Q2z!{0%O2Q5uQ5zg01>`S62!t6'!s%/R!tB$!t='!s19R!sS&!s~$g01?FS63!tg+?iS64Q1R!tg&4O2i2Q1m!sc$Qi2R1n!s1$RS65Q1LQ1L!tn&1LO2S66Q5tQ5yQ!tl84;!tlE!sJ$!tl+Q!tg'Q64Q4;!tb,!t]%!tX'7!x/%!tX'IO2S68Q5s!yN%@MS69g01A2S6:!t\,5rQ5r!tT:6:!sr&5rf0O1!t>&OS6;Q4_Q1IQ68O<S6<OBOBS6=O<O6!#3d~!#3d3!#b|$!zl$6>!#b|+5y!#b|'5z!#b|16?!#b|/5y!#b|36@!#b|/!sh0!sF$A!#5+Z!$#[Z!#~mI!#_\,2BO1S6BO3S6C!$#'L6D!st$3!~{$!#~n&2E!#~n36E!#~n~!#~n;!s+$!#5|5i2S!#[z&!uL%Si2T!s8'!uX%TO4O3O6O8g00:]S6FQ2Yg004CS6GQ2nQ1H!#>]%6HQ6HQ30Q11g01AQS6IQ6HO1S6Jg01B3S6!#=H&g007iS6LQ1G!#=u&~O2S6MQ52O2O1S6NQ4_O4g01C3Q6Hf0O2S6OO3!#>a'CUS6Pf0O1!sf&56O2S6QO3O2i2U2bs!w]$UO2!#>f157!#>f0:Q5fg01DRS6R!sM&!$2:$BQ3Cp,2Zs!#^V~!#^V~!#^V2!$0LFi!#qI&6S!#_'I6T!#_'+!~R$f1O2S6U!#_556VQ!#vN~!#vN$!s+$!#]mH6W!#CT~!#CTK!xC3!#vaU42!#CQA!#7w%1BO2!#vN~!#vN$!s+$!wIJX!$32A!|l~!|lf!#ae=pO7S6Y!}3I!#sF%!#rW-;O1O3S6Z!#`EP!$%%&f1Q32O2S6[!#`A%1!#rA$6\!$>Y2!$%;-!$YK'!$%8-6]!t6$!yE~!yEO^!#N>~!#N>j!$@KViQ2s!#NP+S6_!#fTG3!#g~,!y5?!y+%Q1Qf0Q5pO2S6`Q1OQ5pQ4:!#@/%!$KW'!#O%~!#O%RO:Q6FQ!#?=,Q6JQ!#?''Q!#>~-59O2S6a!#~,$6bO1S6c!#YO&O4Q!#>z+Q!#>u&jO3S6d!#He%!#>g5:!#>g0;Q5e!#J;&8O!#Ro&5j!so$eS6!se3;O4eS6f!sh->Q5dQ!#V]-!uRAf1O1Q4[!u37!$lJ'!u3+!s-$JQ!#X:+3CQ4[!sN%!s++C40!tN%!#gz%1!u<&!s5%!#X3~!#X3~!#X342iQ5n!#@[+!|&E!u|$f0!ux%!{q'!w%$!#Wv~!#WvT!w~'!#Vq,5rQ4[O1S6gO2S6hO2S6iO2Q5v!sR&6iQ!#Wm$1QQ18!uL&2S6jQ1O!sI+O2S6k!#W~$!s?/!#X%/7O2S6lO2S6mO2S6nO2Q5|Q6jQ6k!s+$nQ5}!s/$j!#Ww%6jO2O3Q!#Wr2!#S/&OQ61!z^/!|j%!to'Q6iQ6mQ!#WG^!#VZ'66Q6hQ6l!#VO_!#Uv'68Q6gQ17Q69Q!#UaK;Q4[Q17!#3F&!vj$oO<S6pOBOB!#UQ{!#U9$6lO2!#U6+!s4%O!s1$m!#U60!#U3/6l!#U32!#U0/!sb0120!~>s!#BOO6S!#<MD!$?/1^O1O!#<,&S6qO7S6r!#C4'6r!#BOBQ!#<@&!$aL&6s!$Nd$1wO2S6t!|[&UQ1Of1!s;&uO!$a63!{e%2HtO!t+%!#3o~!#3oK!s+$S!s+$!#UQ'Q1GQ3C!$it$6vg01EgS6w!$Ui$6xO6!#=>E6Q!se&yO1S6z!#:y9!#=e&=O2S6{!#;%-!#<O2>!#=60AQ5cf<!#m\'!sn'@O2S6|Q!sq$!#mJ25A!si1EQ5bQ!#mE5BO2S6}Q4_Q3PQ3Pp,4C224!#=a&P!~1$!#m@$P!#<3~!#<3U5oQ!#ka$2ZP!#kb~!#kbWPQ5uO2Q5v!s1%!#:F%3iQ1O!sC'S6~!#k5%!s<+zO2S70!#9t$3iQ6~Q3iQ70Q5}Q3iQ3i!#jm&i!#9tC!x<%!#j9&PO2S71!#j<$Q!#ee~!#ee96>Q6?Q6@Q!#dQ=6DQ6EQ!$]h~!$]hF!s+$!#32>!~jFM!|d%72O1S73Q4_!~j?DO2S74!~j?E!~#1GQ5aQ!#`^,2ZPQ1D!}q$2Zz!}P~!}PM6TQ6VQ!$>?~!$>?R!#^K~!#^K~!#^K3F!#^KID!#^K~!#^KT!#^H~!#^H~!#B`$!#^%JGQ2sQ!#]nX!#]d-!~q$5!#]dC2ZPO2!$HA/7!#q2~!#q2Q!#]c~!#]c~aQ!#]6IG!#]6P!#]++H!#]+0!#@L~!#@LU!#],NFO2S77!#],$78O1S79!#],2!#\s>G!#\s3`Q!#\C/NQ5_!#E`/49!|4%Q2TQ5KO2S7:!$sJ$!s;$3!%8/%7;Q3X!w'%!#F'Q!$NM~!s%8Q!#T\/MQ2Xg01g4S7<g01d:S7=!#x`$fKS7>!sJ$aO2S7?Q!s?$Q!s:&_O2S7@!s:1]O2S7A!s4'!w[&2S7B!$Fx$g01i2S7CO2S7D!tH%Q!s/,<!sr1^O2!s7'!sx+\O2O3O3Q!si%E!s`:bO2S7F!s:1`O2S7G!s4'XO2S7H!sq-I!sq'!s/5!tw5E!sS=!s/5!sS>!u,+!vx+GQ!vI%!td&J!sP'J!st4J!s/O!u95!sS>E!s\6!#4~%!$L:4!s$Q!$nx+1\\S7KQ12Q!%?=$2O2S7Lf1Q!s;/4O2f3!#@?&O4O4!#WsC]!#m?U!%-d-!%>t${O2S7MQ2uO3S7N!#A2'!#<|&!t3\!$pn'!#Xe+SO8O8!t%D!$j>O6O6!#ZZF47!#ZJ&7O!uTE!$Z<Q!th97!thD!wL/!%ND%2S7PQ4FO3S7Q!$ZYI!t2Ae!~`$>O2S7RQ2sQ7P!w\'!u,:8O6!$Z|0!vA~9!vAI7MQ42O3S7S!v10S7T!v4Z!v%&M!so+U!tp;:!v+a!tS@!xO$!xm&:!xm+V!|D+!v7FV!$a$&!$oL:{O1S7WO1S7X!$M`/7YO2S7ZO3S7[!y,0!ub~!w7,!sSBS!t`~!t`+!t3%!w4I!vB&!u5'O7S7\!#4uY!#Q7E!}YD;O6!#7HE!tN]M!tNB<!tN~2g!w[-!tN:=O6S7]!tQ-!xoW!$jR15KO2O3S7^!#;f+7PQ3HO3S7_!}IO_!#<8%`!#<W,iQ44O3S7a!yW+O8!s$5!%2|BV4__x!#H?$Vi2W4__x!sB%Wi2X4__x!#RM$X!#RS%B012Li2Y4__p!sN%Yi2Z4__p!sN%Zi2[4__p5!s4$[i2\4__p6!s4$\i2]4__p7!s4$]i2^4__p8!s4$^!#H7G1!%E^&3Q1I!$kX$!%7L%f!%ab1Q30f5!#oN$3e!sP$!$l]$7!#T\%3Q1DO2!$lZ+!$k|$f3O2f8!sU-:!sU&6Q1B!sU66O2f;!sU'!sP%5!#Za$6!#LK&f6Q7YO2f5!sM16!sM%8!sM+!$:f%6!sM19!s<%!sM/!st$9!tV+OQ18f8O2f@!s7/;O2S7bf!u&$0Q7bfD!s|/:!zW$Q1Gf;!$XF$7c!#NJ'7c!vy$!sM%!uf%!vx1!s+V!#XR&V!s+$W!s+$X!#Xd$!s+$L!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!$zT&FAQ29O2S7dQ3sQ4B!u-%!$F]%O2!$zq$7e!%dg&!%I;%!x\$!sA%fQ2JQ2U!$8^%FA!${P%Tf1fHfIfJp,3DZF!s+$Sp,2DSp,2HZp,2HSp,3HFAO!#T8$!#ZL~!#ZLM!#SE$8O2S7gQ6w!%HZ$7hO6!#S{+!#UL%JO2S7i!#T-%j!x[$4!s`&k!xn,4!#T:%l!s4$i!#U{%mO2!#U^4N!#U^0RQ5^g02F6!wS&!ws%7YQ1JQ6}!#th+PO2S7nf;p,3AmF!$;C~!$;C~!$;CG!%b>+7o!sVBv!$;C[!$z\$!w{$pO2S7qQ1OQ7!$;M~!$;MfS7r!$79~!$79~!$79,!%Z<45B!#>2$s!xh+t!$7RE!x6+!#t0$uO2S7v!#bJ,FA!#{p~!#{pT!x#~!x#~!x#+!wy2PO2S7wO3S7x!x@0!#L:$y!#C0'!x5E!x3&P!#<0$0Q!#M%$z!#g^/!x:~!x:VO<!#8w%7jQ72!#8V'6M!v5&{Q!#8K8R!#8K0SQ5]Q!$\\31J!$\\$6WQ6XQ6^Q7r!#hvD7mO1S7|!#h`NS!t[1UQ5\Q!$F;3U!sK1VQ5[!#hs57n!#hh&7;Q6}!#h]W!{[~2!{^7!#a$$7Lf!#z:'O4S7}!%8>Z!#V_Ei!#RAHy!#S{:!tIX!}S$!#MOI!#MA$!#7+'!#w|I!w#'!xy&5!xy+zf1!#Hh01!|,&~Q1Gf!%kZ%8!#o9+80!#Gm'1!#7z$81O2!#xf5V!%fX+FA!#EQ$O!%r{$!#88~!#88L7gQ!#D{,7{Q!#DZ&7lQ72!~w7V!|u1!%&2'!$9{6WO2S82Q4_Q5XQ5Xp,4C488!}L&5X!wT$!$;?$X!$9{~!$9{U!$+B`!#9m$XO2S83Q5nQ83!#9ZA!u}+Q5XO3!$+P~!$+PS1c!te$!$;<%!s1$!$N\-!u]&4Q1O!sN'S85!#QO$!s<,zO2S86!$;G$84Q85!s+$6Q5}!s/$4!$;G%84!$;GD!vB$!$zD&X!$~Z&!$;D~!$;D^!y^D!#^0Ys!yj/!sS?83Q2gQ!$xc,!zA<!ww/!$xR$!zF~!zFT!s+$!$=KXWO2O1S87!$=HAYO2!$=E>ZO4eg01FHS88!#5S$O2O6!s$?g01FiS89!sl-!%:B%|Q5hO3O4S8:eQ8:g01H0!#6O%!%:x%Z!s/'!%:v&!%;;+!sJ+!su'!%=/+!%@=&!%>A+!%>y&!%?\'!%@7'!sS,!%AA&!%A~+|!#7{&!#zK@S8;f0O4Q!uY08;O4S8<eQ8<Q3a!w]$GQ6BO1S8=g005DS8>!%JH%6ES8?Q2n!#n1$8@Q13Q50O1S8Ag007MS8BO3O2S8CQ6L!#H$%O!&$@$1Q8=Q!so%Q8?Q!sb%1:Q7WO1O1S8DQ!sb'EQ6LQ3WO1O3S8F!sc=3?O1S8G!s^$S8HO2S8I!tE$4wrap!se%J!se>:O1S8K!tE+L!tE$X!s^%M!u&>5O1!s[+N!zt$JO1S8OO3S8P!s^=7XO1S8Q!sa+R!tz%hold!tB%S!tB>4Q1:Q3>!#r6%8T!sl+U!sl$1x!si%VQ1WO2S8!s'$XO2S8YO2S8ZO2S8[O2p,2H9Q3aQ8FQ8[p,3H25!s5$JQ8Zp,3H12!s5$MQ8Y!sD$!s5%PQ8Xp,2H7!s4$SQ8W!sC$6!s5$VQ1!s5%!v3$4!s$/!uF-CQ6LQ6M!x|2!xX$!%Ao'3WO1S8\O2!sL2I!sL-y!sD4L!sD+g01I>Q5JQ8\O2S8]!sQ4N!so-VQ54O1S8^O2S8_!sO2R!t|$|!s<2U!se04WQ5CO1S8`O1S8a!t;&1!#ew%!s$'S8beQ8beg01JFQ4R!xE$4Mg01KNS8c!$3Z$KnS8dO2S8eg01M6S8fQ12Q8dQ8AQ4~O4Q4MQ8eQ!s=,DQ8\!s=6GQ4y!s=6KQ8]!s=5!{0+^!sY6QQ5@!s=6TQ8aO4Q2WQ8e!#3q2S8gO3S8heQ8hQ3a!vV$aQ7d!$S`%!$gA'!}S%2S8iQ1O!%V]&1IO2S8jO2S8k!sU&!&$}5:Q1=O1S8lO1S8mO2S8nO2S8oO2S8p!s]'SQ1OQ1J!s]&!#I}$qO2S8rO2S8s!sM&!%AO'!sB%tO2S8u!sB&!$hk/wO2S8vO2S8w!u>2!}o$2S8x!u>%holdQ2EO2S8yO2S8z!t8'!$VR&!t8%{O2S8|!sq11xO2S8}!%}x$x!sk&~O2S90!~-%91O2S92O2S93O2S94O2S95O2S96O2S97!%jR$!w5$!$Q,~!$Q,Pf0Q7d!#M\&HFAO3S!&B^%!#^q~!#^qj!uu/!vSN!$Lw~!$Lw,!%+A=!#dNB!%?+16O!$hp,99O7S9:!#Uk'99!%+AT!&K<$9O2S9;O2S9<!#xC$!&Xp1!$MZ4FAO2!yD2!xf%!#_{~!#_{L4Q3aQ8kQ9!#;K$iQ8j!|y~!|yL!yXs6SQ3pO!$<{0!xpGS9>!xs+Q6sf1O2Q!%<M79?f0Q8j!#8G%p,2Hw!#YU~!#YUS!xB~!xB~!xB@!~tJu!~d+@!xo-9@!~aZ!$+>&O!&Vh%!~[88i!xw~!xw`!~O&pQ96Q!&As$8o!y3~!y3~!y3A!y0@44Q2sQ!$4?'!~y$S9A!~|T!~y,1QQ3W!#q@$3WO2S9BO!&dn$9C!#367f0Q3ZQ2TfP!#3+~!#3+_!%%5$8mO2S9!&Xy,8mO!%%8&8n!$1$0S9!&Xy08m!%WH39!&Xy0!sh0!sF$G!#4L~!#4L~!#4L5!$N'0!#@OP8l!#@O,!#4YY!$9G%1Of1!w03!zE,2UQ2TfM!zE~!zET!s+$!#_H'Q3aQ8sQ95Q3aQ2SQ8!$'UN!&HnB!tE/S9H!&C{&BO2S9I!&C{,B!{[,q!{[3J!&C{0B!{[5K!{[1q!{[3L!#7$~!#7$~!#B:$!$n|I!&nX43AO1O3S9M!{NW6[Q1OQ34!vn3!{A&Q!%MR~!%MRR!s+$!{81uQ9!s/$3mQ8t!#R<~!#R<K4@Q4A!%[k~!%[kT9NQ9IQ9JQ9KQ!|4~!|4~!|4T!$r[$!{yRS9O!{|1L!{|:S9P!|#~!|#hwQ93Q3aQ6jQ8v!|#~!|#M9>Q!#OE$v!%>r-!#OD~!#ODp!v2/!vP5!#Av~!#Av`6q!#T`-q!#A<T6tO2Q6u!#A-76j!x;~!x;_!{m&zQ9!#nd$xQ8y!{m~!{mVy!'E{'2Hh!#X4~!#X4~!#X4~!#X4~!#X48!$&5'S9Q!#X4-Q!#96JR!#cr4E!#J\+!';,1!#9C'Sf0Q8x!x}~!x}`!|X&|Q91Q3aQ3iQ8{Q4D!#?9~!#?9VQ9OQ9PQ!%5r~!%5rR!s+$!#=,/90Q1W!vm$}Q8~!#4>~!#4>T~p,1xp,2Hx!#4;~!#4;~!#4;zQ9RQ!}[%}!vB~!vB]O4!$&;3!$&?&!#y=&g01MVS9TQ4RQ4wO2S9U!#T:$9UQ2!$h,'!sT'Q!sO&xO2S9V!sO&V!#f3&!sO553O2S9W!sO&WQ8n!sO;4O2S9!'%n%9XQ8q!sO;5O2S9Y!sO&Y!sO><O2S9Z!sO&ZQ1w!sO;?O2S9[!sO&[!#7?&!sO6CO2S9!'&k%9\!tI=8`O2S9]!sO&]!#89'!$'k1O2O2S9^eQ9^eg01NZ!$8G%8c!%eR$O2S9_Q8f!%e`%4wQ29!$&<$!s=0xQ1IO4S9`!s@353Q8n!sW554Q8q!s=65!s=9<Q1w!s=6?Q2E!s=6C!sk88`!sT%2WQ9_O1S9a!$8r59bO2S9ceQ9cQ8BQ1WeQ1Weg01OcQ4RQ9aO2S9deQ9dQ3ag01PlS9e!$9F-fg01R4S9fQ2{Q5QQ5TO4S9gO4S9hQ30Q!sT2Q!sO&IQ!&UR$5KO3S9i!s]&jO4S9k!s]A6Q18Q17O3S9l!s]&mO4S9n!s]AF!t<,o!s]&pO4S9q!s]>M!sO&rO4S9s!sO>L!sO&tO4S9u!tW@8^!u6,v!s]&wO4S9x!s]@!&Z>2i!%'~'9yQ5PO3S9zQ2|O4S9{O4S9|!uM@!sO%}O4S9~!sO=9v!sO%:0O4S:1!$-]$:2O2S:3O2S:4O2S:5O2S:6O2S:7O2S:8O2S:9!$-b%!}T$6}!$Qi%n!$/S$::!#FP~!#FP~!#F9$!&:]O!$XQ+!#ONO!'[}&81!#a<7!$0i~!$0iq!x;~!x;f!$/e,!$^;E!#KV+:;!x>P9<!{g$~!{g&<!xA7!wc%!#K%~!#K%O!#<J&!$hc&7{!u3&=O2eg01T@S:>Q4RQ5QO2eQ2{p-0g01UES:?!#3E&gO3g01UbS:@!#3e+g01VfS:A!sK-S:BO4Q!su%:BO2n010!s#$20101eQ9heQ3aQ9kQ:9!#3^+!'B?$QQ1GQ3[!%&2$2EO2!zN~!zN~!zN'A!#3cOa!#d~P:C!zN'C!vb&!'O{$WO!$dJ6KS:Df0Q3]Q3[fQ!#X`~!#X`~!#X`~!#X`~!#X`27aQ2g!%cl,!#|rI!%:[$!$\N+!y?JE!#Y/0Q9B!'Sa'!$kF&!|~'!yN7Ff!$+k&!}[$!yV~!yVX!#56-6b!#3L'6a!uL,O2e!#4?%9i!#56'Q!#51+jO3Q!#5+-Q!#5#+jO3S:G!#5#+G!#5#5k!#5#$nQ:8!&<m/30Q6s!#5'&CQ17!t]&S:H!$u_'!#v]$:HQ9N!#|P~!#|P~!#|PPtQ!#sH%!%LF$7O2S:IO3S:J!{BV!#sX,!w+%L!w+,!#|^~!#|^eO4Q6vQ6x!'Um'18Q6y!z},Q!u@,!z}-l!z}7m!z}=mO3S:K!z},K!z}6n!z}%qQ:7!#<~,_!#<~+^!#<~~!#<~TQ:CQ!#:k$`Q3^!$9U~!$9Ua!v>~!v>AEQ!#7[-_O2!vF~!vFY!#Ek/!%Gy'Q77!#7[7o!{\7p!{\=pO3S:L!{\,L!{\6q!{\%sQ:6!%-8/!#7['7;!#7S%MO2S:N!#7V,iQ:MQ!'@\O!#7V~!#7V~!#7V-uO3S:O!#MP1P!#7N\I!#;T'Q!#7Q5!#n%~!#n%RS:RO4!%'D'!zv,!%'D+!zn%S:S!zq'5M!zq7r!zq=rO3S:T!zq,T!zq6s!zq%uQ:5!#7O,X!tT&:!#7G~!#7GYZQ2TfR!#7G~!#7G~!#7G~!#7G-XO2!vF~!vFY!#7G/m!yy&j!#7?15L!{L7t!{L=tO3S:U!{L,U!{L6u!{L%xQ:!&G$&1J!#Gt21J!#Dh%V!#3I%WO2S:X!#7J+2SQ:WQ9H!#7J~!#7J~!#7JU2vQ!#Go$Y!#7J1Z!#7JY4!#Kx-[!#Gu~!#GueS:\O4!y1'8O2S:]Q6w!$}v$:^!#7]-1GQ8_!sJ&!#Fc+8_!#H>-S:`!#?c'v!{J7w!{J=wO3S:a!{J,a!{J6x!{J%|Q:3Q!$vo%!tj&!%<{$9yO2S:bO2Q::!%b&%QQ!#m1$2S:cQ!+9V%1WCS:d!tT'6LQ:bO1S:e!%0K$2|O3S:f!#8b~!#8bM!#YUn2kQ99!#Y'-!%7?[!%Q41!w>%gO3S:h!|N+iQ:;!#QGD!#4Q%31Q9;!wy+!#_{&!s~%jO2S:kQ:!'Vr1!%Q?%!$pK%!s{%!#;r~!#;rL3aQ:cQ:f!yW~!yWM!yT3!%ClO:gQ2sQ7!&-0+!x99Q:c!%<6~!%<6Rg01Y@S:l!~@':bQ4_!#vn~!#vn~!#vn2:i!#vDR:k!#v<~!#v<~!#v<~!#v<~!#v<6!#61$:h!#Ox%m!#`E\!#vG$1GQ:j!#Ou+!#vL~!#vLeQ5wg01ZOS:n!'Xe+!#?,&!%6V%1IO2S:oQ5~!$12%:nQ5rQ1Qg01ZiS:p!s`+!sX'!&qm%3!&2C&:q!'HQ,!#6|~!#6|~!#6|+!&42+!uU&rQ2s!$zU+!#74<o!'8[~!'8[S:sO4S:tQ8=!#=u%:bg01[KS:uQ6Bf0O2S:vO2Q1OQ:v!{>$bQ5sO2S:wO2O2p,2WFf1g01\5S:x!sj+Q!se%!v7$yO2S:z!sh$yQ:wO2S:{!#?4$!s<+!s~%!$>,$O2S:|Q5|Q:zQ:{!sJ4!%T=,IO1S:}O2S:~O2Q60Q:zO1!%Tk@:yQ:y!zY&!tg$;0Q:wQ:~!&{|9G!&{|EG!sS&!'RW41G!'RW9;1!vB$b!tX'bO2Q5sQ:}Q6<!&zy$f0O4Q:|!#Fe~!#FeN!#6|5!%f~D!#FAV:h!%fQ/S;2!#y5APQ2gQ:m!#yl5!tL9!swI7!+Q@L!s+$!vC'!#GI%Gf0!#GF$;3f1O!%,M&GQ;!&2w$S;4O2!#Gw':jf!$T`%2Q7~O!%fD9!|`&!sd$5p,2FAfG!#YS~!#YSRi2_3Hx!v>%_O2i2`3Hx!|2%`i2a2!s2&aO8!$JI2Q!%Xu$!vN%6O2Q:=!~}&!#O{%Q!#Ov/;6O1S;7g01XCS;8g01XcS;9Q5P!si$O1!#P5%!#Zs%!#R/-9zO4!#RV4{!#RV<{O3S;:!#RV';:!#RV5|!#RV$~Q:2!#k;2:NQ30Q2K!u=6f0O1Q;8Q;9Q1IQ18O2O1S;;!u2-!vM$!#kc$0!#kf$!v4%!su8!&0e$;<!#S+,;=!#S+~!#S+~!}C$!'\RF:P!#QzI!'[g&:Q!|k1!&xe~!&xeSQ3aQ2KQ;=!#AS~!#AS~!#AS,f!#ACH2K!%n%~!%n%S!#QL+3PQ4_Q4DQ:RQ!#AT-3PQ!#AE03P!#AE$;>!#AE&Zf1Q!#A@'3P!#?M%?!#@T%;>O2S;!&AC%!s<+7;O2O2S;AQ5|Q;?Q;@!sB,!t3%:}O2S;B!#@v$;?!#@vH;0Q;>Q;B!#@k_;!''z&71!#@26;A!#@2~!#@2~!#@2[3I!#@21C!#@2GO!#@2L!swH!#`v113Q1>O1S;DO2!%99+!#@MV5p!#@C/5!%]g%;E!#@C,3L!#@C+1Gf1Q!tE$!#@J:;5!+8u$G!%9f~!%9fW_!#<W%`!#@+/!#{^,:S!#<c<7kO1S;FQ!#=N/!#?Z15M!#?Z6}!#?Z<}O3S;!$<L+;!$<L6~eQ3aQ:1Q1W!#sV2:X!#B7,7O2S;H!#?eA7!#?e'I!#?e:2SQ:W!#4b%!su58O!'?>$!#?]$J!#?]~!#?]~!#?]H2wQ:Z!#?]O5Q:[!#?]2!$+8~!$+8QQ3aQ;HQ;J!#?]~!#?]~!#?]2:!+02BQ;H!#?]~!#?]]1JQ4[Q9HQ:\Q5wQ!#_v-[!#_v1!~9$K!#_v4Q!#_q5:q!'Ri%6o!#_a~!#_a~!#_a-!#_Q$!xUF!#E4~!#E4SS;LO4!#Dx+1J!#Dx11JQ6gO2S;M!#Dx&S!#Dx-1J!#Dx%N!#Dx&MO2S;O!#7<%!s<':V!#Dx$PQ5|Q;NQ;O!sB,!$#0%!#Cd,7O1S;QO2S;R!#E0%N!#E0LMQ;R!#E0b1JQ1J!#gQ&JO2Q6gQ;QQ6p!#E8-P!#E8~!#E8~!#E8[2v!#E8/!#E5GY!#E5K!tIAi!tIT4!#ED_7!#ED07p!#52%S!#ED+f1!#EC+6\!#E<?1S!#E;~!#E;o:]Q!$1<&:`!#B996LQ:_O1S;TQ!#B|/!#]o2v!#E;5:0!#E;;:0O3S;!$9k+;!$9k5:1e!%'l7O4g01]:!s}-!%#B$!t$$O2S;VQ9gQ4MQ;VQ9j!s/'m!s/'p!s/'r!s/'t!s/'w!s/'{!s/'}!s/&:0Q2WQ;VO!&7w7S;WO4S;XeQ;XQ4IQ8c!s%$dQ12O2S;YQ6:O2S;ZQ;ZQ8cQ!s7$p-0f0!sM+p-0f1g01^CS;[p,3RNGQ8fQ8=Q6:Q!'?A,f1O2!+C=$f!+AX%b1si2c1kn200112P00012112b12ci2d1a!s?&d!s?'P12R!xu$dS;\Q8f!t]%!t<$!|a$4~Q52O4Q4_O4S;]!uw$Z!sN659Q3WO4!&W++S;^!sS=6Q18O4Q4[O4S;_!sN<4~Q5B!tK+`!sv=F!tK4a!s{?9y!s{+b!s{=D!ts&!sN$c!sN=J!tK4d!uH@W!s{+e!sN<8^!v@/f!z,$ZO1S;gO3S;hO3S;iO3S;jO3S;kO3S;lO3S;mO3S;nO3S;oO3S;pg01_HS;q!yZ%!&mx'!+Qn$5sp,3FpF!&Is&sO2S;rQ:s!#MF~!#MFj!#9A[!&cS22O2O3S;s!#9WG!sc%;sQ2uO3Q2sQ!&ct'O!&n@R5!~k$t!$@l';t!$'#$7zO!'Lf0!&d-~!&d-U:Q!#4A5!+BH$O2S;ueQ!s&'4IQ;ZQ;\Q;^Q;oQ!zD'Q1GQ1t!%tO$;vQ13Q1AO1S;wQ3\!#JI'5r!|^+1S;xp,4FpSs!zh&;xO2S;y!#JX~!#JX~!#JX3r!#JXB!#N#-!$'h&!#Jj~!#JjTzg01`SS;{p!,jW';|!'q?+1SQ18O3S;}O1S;~!s<%!sQ%GQ!,+:$1!{q$c!sf,<0O2O3!#B8$S<1g01a4S<2!sG-3Q1T!#\L+<!,iL%<0!sE$!#Bs&S<4g01a[S<5!sa-6Q1O!td&2S<7!sl$!s7$!sl%Q!sl$8!sl/8g01bBS<9!sl-:Q;}!uX't!uX$!sT';g01bhS<<!sT-=!sT,<!&yV$!sU+>!sf$2!tD$2Q;{!,A^'<?Q!vM'!s:$!vL'3[!vL$!sN,@!vK/AQ<2!sA,B!vE1@!vE&@!vE2CQ<5!s[,DQ!v40@!v4&@!v42EQ<9!s[,F!uX,3[!v-0GQ<<!sN,H!v$-@Q3C!sN,I!s_$!s=$!v#%!,g0&<J!v#,1J!v#,2T!v#%!sN+K!v#/LQ<2!sA,M!v#1K!v#&K!v#2NQ<5!s[,O!v#1K!v#&K!v#2PQ<9!s[,Q!uW,2T!v#0RQ<<!sN,S!v#-KQ1J!sN,T!s_$!s=%!y$%!,HP%<U!y$-P!y$-^!y$&!sN'V!v#/W!y$$!sA'X!v#1!%Kh%<V!v#2Y!y$$!s['Z!v#1V!v#&V!v#2[!y$$!s['\!y$-^!v#0]!y$$!sN'^!v#-VQ3P!sN,_!s_$!s=$!v#$p!,mx+<`!v%+!s<&!y++P!#3S%!sR,a!v,/bQ<2!sC/c!v/1a!v/&a!v/2dQ<5!s]/e!v11a!v1&a!v12fQ<9!s]/g!y4-P!v30hQ<<!sP/i!v5-a!'d2$!sR+j!sc$2!t=$!v7-IO2S<k!#6y,I!#6y$<lO1!vJ6I!,qk+!s`$mO2Q2L!vJ/n!vJ,!sH$o!ue$!,sA$Q30Q2MQ1OQ2!$mE$!uk,p!vJ,!s]$q!s]$!$,2$!vR'I!t9$Q1Q!se$!vR0r!vR,!se$sQ<l!v$'m!vR0t!vR,!sP$u!sP,2L!vR2v!sc$2!t=$!vR%!,x#&<w!vQ,2=!vQ&x!vQ,!#:I'2=Q!,~]%!s^%yO2Q2?!vO/zQ!#:D%!sG%{!vN&2!$2e%2@!vN$?!s7$!ug,|Q!#:?%!s\%}!sK$=!vM/2=!t7$!vM$?!vM2~Q!#:7%!sd$=0Q<x!vL'y!vL/=1Q!#:2%!sO%2!sO,2?!#:2/=3!sa$2!t:$!yv&!-+9&=4!yv-_!vK%=5!yv-FA!yv'_!yv%!s`+6O2Q1d!vM-=7!yv%!sH+8!yv'_!up&e!s7$d!s7$!uh+=9!yv%!s]+:!sL$_!yv0_!t9$!~4$d!vO1=;!yv%!se+<Q=5!uH&=6!vP0=!yv%!sP+>!sP,1!&SH$!sR,?!sc$2!t=$!#s}09DQ9EQ9FQ9G!%fx/!#F6-!#E^-!#F&-!#FH-!#F6/!#E|+!'I:<!s%74M!'j`$cNS=!'j-%g01dcS=A!s1%eL!s-&m!$J-&=B!'hX&eO2S=CO3S=D!'i#0cO2S=E!s:'FQ!ss$Q!s_,YO2O3S=F!#Xt$!'gs'g01g`S=G!s1%hI!tr$IO2S=HQ7HO3S=I!t61fO2S=J!t6,!s/%!t<,GO3!sW1ZO2S=KQ!t1$Q=HQ7BO3S=LO3S=M!#ZS&Q7CO2O2S=N!v<%Q!v7'Q!u],G!s/'@Q!u<4Q!tt+!ti+=C!ti3=EO3Q!tB6O!tB'!s/+N!s/4!sJ~!sJ~!sJ~!sJ~!sJ~!sJh!#Q'%O3!s$~!s$FS=P!#n7+!'5j$!s+4!'o~$8O2f;!s2&;O2S=QO4f4!'6<+f!sO'6O2O4f1!so<9O2S=Rf;!sa-5!s2-3!sS&!s8&f7!sc0:O2S=S!sc/!s$%S=T!#pDC!s=8g01i^S=U!#\zU!$5:$_O2S=VQ5nQ2f!#\7&6!%JGI!s]%tQ12Q!,ZW$=V!'hX%3@O2O3!'he&6O2S=W!&HT,S=X!t1,!ueOQ!u`]!#?T$Y!u`YM!u`4Y!uS'}!u`-3>O2S=Z!u`0[!u`Z3x!$thf!'m-'H!#<2$\!#bCG=\Q2g!'vy+!u?%]!wy~!wy33w!wn2S=^!$hGN7MQ3HO3!w|33wQ7PO3Q=\O3S=!'?>&O8!wi~!wiK]O2S=`!wdI`!wd6a!wd[^!{i[3wQ2iO3Q=`O3S=b!vkL!'xBP7]!x^G!vc&;O2S=c!'{@$=dQ!'x5/=eO!'x5^=c!so+f!'mh:>!'{;~!'{;1?O6S=gQ!'z[>!'z-<@O6S=hO!'uky!w@%!'ukO!v|+O7S=i!tc~!'y2N!tc0j!tcC!'wrE!tn@Z!#5H/S=k!suaW!su2l!#4Y_7aQ!'u#-44O3S=!$gI&S=n!}ZG=mQ:rO3S=o!sr-a!#=4%;w!$Mz1!s$3S=p!'u8H!$/w$!s+$W!s+$Xi2e4__x!'tP$ei2f4__x!'tP$fi2g4__x!'tP$gi2h4__x!'tP$hi2i4__x9!s4$ii2j5__x1!$6m$ji2k!s5$!-&F$k!s+$!,ah&B012Y!s+$Z!#RtP=5g01jBS=q!#T}&r!#U>$f3!#Wt'f;O2f4!#We-sQ<xQ!sY,t!sY&6!#[u'!sY$7!sY/u!#bL-f;O2Q1Of;!#bJ0=vQ;}!s~-w!#Vq&Gf!&`W&!#cs%f5O2f<O2S=x!t1'!t-0!-C[$f<!t-0Q!sw'f:!so,6O2S=yf=!tz,!'w>%A!sq$Gf<!'wm8!tK$zfB!s<$!sX%D!sX&;!'wp8;O2fE!sU'!sP%>!'wI$:!#ZN%Gf:!'vz$>!sM1?!+Nv$={f!-YW&Gf=!'w]$?!sw4BO2S=|!ux%!u7&!sz-!uv%@Q18!'EX&f?!s3%!vZ&Gf=!#zE$=}!sw%!s3%~!su'Q=~!#w6+!s6$}!|Y%!w,+!s+SS>!sG?!$8k'!s+$!'x#-e!s+$f!s+$g!s+$h!s+$i!s+$j!s+$k!s+$!'xQ5f0Q!'wg$7fQ2JfDfKfmftp,2ZPfJp,1SfC!$qW$nfufIfPfrfsfyfzp+01Dp+01E!'wj53HSap,4HFAaOLS>!$$P~!$$P9i2l2r!t:%li2m2q!s2%mi2n3H4!tY%ni2o3H4!,l[$oi2p3H4!$<\$pi2q3H4!#53$qi2r3H4!u;%ri2s2r!sf%si2t2q!s2%ti2u3H4!#},$ui2v3H3!uO%vi2w3H3!ub%wi2x3H3!uu%xi2y3H!$SE%yi2z2r!tZ%zi2{2q!s2%{i2|3H3!t4%|i2}3H3!s@%}i2~3H3!u$%~i303H3!u$$30i313H3!u$$31i322r!sL$32i332q!s2%3i343H3!u$$34i353H!wQ%35i363H!wd%36i373H!ww%37i383H2!tN$38i392r!t@%9i3:2q!s2%:i3;3H2!t4%;i3<3H2!t4%<i3=3H1!t4%=i3>3H1!t4%>i3?3H1!t4%?i3@2r!u4%@i3A2q!s2%Ai3B3H1!vN$3Bi3C3H1!v6$3Ci3D3H1!tf%Di3E3H1!tN%Ei3F3H!,Jx$3Fi3G2r!tZ%Gi3H2q!s2%Hi3I3H!-$A$3Ii3J2H!te%Ji3K2H!t?%Ki3L2H!t>%Li3M2H!t=%Mi3N1r!s1$Ni3O1q!s1$Oi3P2H!tR%Pi3Q2H!v;%Qi3R2H!t]%Ri3S2H!tD%Si3T1H!s1$T!$048!,3S,O2S>2eQ!s&'!$09+_Q;n!%tP/!$>?6f0!,25%O!$^V%S>3!$0n'!#oR$B!,1t$Q6gp,3FpS!%+=&gO2S>4Q;L!$83~!$83~!+\gD!%tU$!'~ZR6!-un$!$h-$7O2!,:u~!,:ui!%tJ%!y86!+|H$O2S>5eQ!s&'!y{,`Q;mQ!$>T3!+z}$!$>T'!$>I~!$>I~!$>I%7t!#X9G!$=a\7v!yG&7u!$=P~!$=P~:Q!+vv%O2S>6eQ!s&'!y@,aQ;l!$=P/2PQ3WO!$r=$<O1S>7Q3_!$=M'!$=@%ZsQ;yQ;zQ<`Q<bQ<cQ<dQ<eQ<fQ<gQ<hQ<iQ!$%61<UQ<WQ<XQ<YQ<ZQ<[Q<\Q<]Q<^Q!$+q1<JQ<LQ<MQ<NQ<OQ<PQ<QQ<RQ<SQ!$0D1<?Q<AQ<BQ<CQ<DQ<EQ<FQ<GQ<HQ!$3o2|Q<1Q<3Q<4Q<6Q<8Q<:Q<;Q<=Q!$7B1<kQ<nQ<oQ<pQ<qQ<rQ<sQ<tQ<uQ!$$+1<wQ<zQ<{Q<|Q<}Q<~Q=0Q=1Q=2Q!#}21=4Q=7Q=8Q=9Q=:Q=;Q=<Q==Q=>Q!#z0~!#z0n!s%%!#oG%@!#v63JO3S>8!#v}&!+as,!sI,KO3S>9!#nW$!#w<5!#xY%gO2S>:!#wP3!#zH1dO2S>;!#y=2[O2Q=LO3S><!#oh&!#wh&>=!u23!t|+>;!t3'EQ!tn>!tc,E!tc4?O3Q!tB6>!tB&!s/,=!s/4!sJ~!sJ~!sJ~!sJ~!sJ~!sJh!#y+~!#y+M!#y%C=Rf8!#wX%=O2!#xw3!#x006!s['Qf=!#w~0!#y<7=S!sM/!#y2M<O2!t/3O!+kdC!#vgD!#tO[!#w1Wu!#v~W=c!#n;22u!#vq&b!#y`-HO2S>?!'C6/!utB]!#pF~!#d&+c!#t>'!#s}M!#r3~!vv-!#qr{=gQ!#q+>=fQ!#nC`!#p?OAO6!#p<YB!#r5H!#nvD!#m[~!x>$>?!|m0!t^D!#mzC!#mMD!#ljB!#l\7>7!#l\A!s$/!#l]R!s+$e!s+$f!s+$g!s+$h!s+$i!s+$j!s+$ki3U5__x12pB013Ui3V!s5$!t$$3!sz%!#lAc!s%%!#l66=!#l60Q!#l#6=!#l#0Q<l!#kW'!sS&9!$Lu'!sS$:!sS-!#kI-=!#kI$=!#kI8Q7cQ1GQ=yf>!sf:>!sf%>!#l19=!#l1+7!#i~%!#l-0D!#jG+!#l-6=!#kT-30fG!#jL'!#l'1=zfH!#k',={!#n{$!#lX%7Y!#kK4@!#lD$!u7$QQ=|f@!#l=3BO2!#l:/!sm-!uU%C!#kh-B!s3/A!#ku1?!#kh$>@!tI%!s3%A!#ku'>A!#ku0>@!{r%!#ku[!s+J!#k~e3U!s+$!sh%!#l2HRfmftfQ!#l6=W!#l8IZa!#l>0P!~a$!#W;~!#W;8l!s+$m!s+$n!s+$o!s+$!/A>$q!s+$r!s+$s!s+$!'O&$!'XJ$v!s+$w!s+$x!s+$!-at$z!s+${!s+$|!s+$}!s+$~pB21!#j9%!#f&$!#f<$!#fN$!#fv$!#g0$!#gB$!#i-$!#gZ$!#iT$!ux$3!ux$3!ux$3!ux$3!ux$3!ux$3!ux$3!ux$3!ux$3!ux$3!ux$3!ux$3!ux$3!ux$3!#gE$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$!wp$!%Zs$3R!s+$S!s+$!#h/8!,>U-O2S>BeQ!s&'!#Zp+bQ;k!#a24!&$E$!#a2~!#a2~!#a22!#E&@iQ2sQ!&2['!#grAm!$x4[;3!#4g$;4!#aP~!#aP{;7!#aP'CeQ!s&'!y^,cQ;j!%gG/!#ng<_!#ng+!z8/!,YG&!z8-Z!z8~!z8~!z8,!#nZCOQ2s!,LCWQQ;E!,LC~!,LCi!%Vi&!yg6F!yg+DeQ!s&'!yg,dQ;i!#h9+;vQ;wQ3X!#h%2S!#h%&!#f1M!#gWL!#hSL!#h%K!#iyM!#h%~!#h%~!#h%~2Q!$Vc,!$TVD!#ZPf!#W|~!$=f$N!#Wq:!$<U\!s+$!#NvG!s+$!$;sdsQ=uQ=vQ!$:801IO2Q!$:#,!$4~~!$4~:Q>!#5i~!#5i>!#F_~!#F_~!#F_~!#F_o|!#F_0EeQ!s&'!#9>+eQ;h!#F_4!+im%!#F_~!#F_~!#F_T!%@62WO2O3S>F!#FuG!sc%>F!%@6fWO2S>G!#Ts+G!$%d~!$%d~:Q8!#G:+HeQ!s&'!z9,fQ;g!%o#+!$6R5!%d?$!$6R'!$6G~!$6G~!$6G%!,5{B!&c,$!$6GR7qQ1QQ;S!$6?~!$6?h!%X@&!#Fj5T!$6?'IeQ!s&'88!y?%!+hw8g01j_S>J!sr&!%W/$;ZQ;]Q;pO3S>KO3S>LeQ>LQ2zQ2Y!%O8$>MQ>K!#_R$>Mg01keQ4Lg02GQS>NQ8`Q2|Q4MQ2{!s/H5T!xv${!#y]-S>OQ4MQ6IQ8dO1g01nFS>PQ56O1!s>-Q>P!-{f'1S>Q!sA25=!sT45D!s92Q!s4>PQ5YO1Q2W!s9'!+]83>Rg01oK!'S<,:!s/-:!/-`,!s>17XO1S>SO1!s$?S>TQ8gQ9bg020WQ12Q4NO2Q;WO5S>UO7S>VQ!wg%WdQ>Wg0217p,2fxQ4LQ!wN%>OQ>R!sk%Q;W!+aa$NQ4OQ4PQ4QQ>TQ6LQ>TO1S>Xp!-hn$@YS>Yg022B!/%[&!,Zv-!uF2!/Ji0!uGE!yS$[Q4MQ8dQ4V!%qN%!s4$8^!s=-Y!s=+4VQ4Z!s40[!s40\!s40]!s40^!s40_!s4,~!s=-a!s=+5Y!s/'D!sF-d!sk0e!s40f!s40g!s40h!s40i!s40j!tB,@!s/&8\!sF-m!sT0n!s40o!s40p!s4+8a!s=-r!sK0s!s40t!sY,]!s=-v!{P%!{M$3!s$aQ4Mg023KS>\g024QS>]!']$%4[Q5Y!'a{$>\Q>]!/3#%!/0_+!,b$4!|J414Q5!y}B^O1!t3/4~Q9yQ4_!+h:'>\!u['S>_Q4WQ8`!v3%!'ek11!/T3R!s%~Q!/T:JS>`!sIEa!s;7b!s,%c!v\'9_Q!'hI713Q!sR$!'hN613Q>aO1S>d!sE65Q!s=8<!s\$`!sx8?!wK6!tp$!u--e!s^6C!t988`Q!sT74X!s=9!#[M%!sB8Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9!ua:a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=%!'qA6!s$c!t:$fQ5Q!s/&9i!s/'l!s/'o!sJ'M!s/'L!sA'v!s/'z!sJ39vQ2WQ9f!#7>+f!tG5!%ux$9fO2S>gQ!'mX$!t[%5M!u}%!s=0LQ5Q!s=9M!#8U%g!t='Q>f!t/&;ZQ8dO2S>hQ8f!s4%Q;e!#:T+!s=/d!/E#+!sB4a!sB>`Q5D!s=6_Q5=!s=6^!sp>]Q56!uB&h!#=N39S>iQ8;!#IR%2zQ8cg025WS>jQ2Y!,1R$2S>kQ8fQ!s9,Q!s[$O4S>l!#IX%kg026`!#E'+2|!#E-%>UQ!,2B&8Q>lO3dQ2}!t7$=Q>XO2f6f5f4f3f2Q5mQ>MQ>K!s+$!#K5+f0O3i3W1lpB013Wf1Q>Vf0O6ONQ6Fg00;7Q8@Q8=O2S>mQ>mQ30g027aS>nQ4Rg028fQ>iO1S>of0!$'\$6GQ8@O1S>pQ!0@}&G;S>qf0g029jg02;2Q8gg02<:O2Q>oO2O2Q5TO3S>rQ!,/S&f2f1O2!,/\%f!vF$sO3S>t!#b#+3N!t\%==!%}^,>iO4S>ug00;cS>v!s@$3RNGg00>?S>wp,2fxp,1RQ!#H?$Q>YO5S>xQ!sA&f0!,,S,2>A!uT$O2O1S>yg02?CS>z!,'{$Mg02@J!sF%3S>{!sp$O4!$,q$S>|i3X1R!vu$XS>}O2Q6FQ>mQ>}!s/'mQ30Q!tq-Q!tT3!#H|$~g00CAS?0Q!s%$!u'$:eg00D`S?1Q4_!,#T$O3S?2Q;<Q!s:$Q>^O2S?3O3S?4Q8O!s<$[!,Cn$?5O3S?6!t~&Q!wn'Q>qf0!{G$p!,3l,|O1S?7Q8B!~`%>pQ8H!{U$pO1S?8!{N$!x+&?9Q!we0OO2i3Y2R'!u{$YS?:O2S?;f0!ut$|!ut$n!wz$of!,0e%>pQ!xr/!&g_$>s!#h$&!xd+Q>u!vX;1Q>yQ!wT0Q!tB%!t9'3!t986!t9V4!t95!t#57!t#V5!t#2!u8&!t#19!t#V8!t#3!sT@9!sT0!tS&!sT<<!sT1!sL:=Q>~!{/%Q?2Q6LQ7gO1Q?3O3Q6LQ:]O1S?<Q!za%=!sr&S?>!&;y'!s}<!,7/'>[O2O1Q!}]+Q>_O3!tdB>!td$!t>'!vn%ef0O1Q?>!075%7gQ12!sf;?!uL2!sa%3O3Q!uC&!t$+012Jf0Q3P!#{x$!t^@0Q?4!sg2!t[&:]!t[>@!sc,!tX'!tP61J!#]^$!uH@!#3'&g02AMS??Q6G!sw$6Gf1O1Q30Q1!s3$2O1f1f0!,Hc':uf3f2O!s/&1!#4L$!0]W%!sI,!#81$!s/$0O2!sc%6Gf3O1!sA$!%/a&?AQ?@!sB&4O1!t$$!sB&g02Akf2!tJ%f0n20!&7g&12!s-%0i3Z2b!$EE$Zi3[2b1!s2$[!v#$RS?BQ!uM4?A!|Z$Z!s+$!,{,$RS?Cf0Q6BQ8?Q6BQ>!,BM$S?DQ>!,R#&>T!$@L&!&tV$Q?DO!s1'>XO2O3d!/m8$3TS?E!~#'!su,g02BOS?F!s7%O2dO3Q>XO3S?GQ5m!#=j$!s+$!wx/!#:o+f0!#:n+?H!x7+B!x70i3\1b!uw$\f1Q?Df0!xq3!sw,Q?D!sx-I!sx+A!sx0Q?BQ!v:2Z!v:&JQ>~!v:'Z!v:3J!v:,~!v:2K!v:1ZQ8BQ!v5&Z!v5&~O3S?L!v5'~!v53!t|-Df0!t{,!up,J!up4!sZ-CQ?J!{c0C2Q>mQ?:fDQ3a!|A;D!v61>pQ?9!#7U+F!#7U6OQ?EQ?GQ3SQ8=Q?D!u>4!x6,F!t+0!u?%Q?KQ?L!sd'J!u|>G!u|62Q>~f0O!#xx$TQ>X!s3,f<O4O4i3]3Hms!s9$]!s?%!s2:]i3^4__rc!s4$^!t/$]i3_4Hinv!s4$_!'+4$n211!}X$1012!}a&!sF$Ti3`3Hfr!s3$`!sSEa2H!#B;$a!sRC!s+$Y!sL'0!sL-12O000i3b1e!u-$bi3c5Hacc!ui%ci3d4Hac!uK%di3e4Hsok!s4$ei3f3Hfb!s3$fi3g3Hv!s3%gi3h5Hpin!sk%hi3i4Hsc!#}J$ii3j3Hs!sx%j!#D7<!};-6Lg00?@O1!}B+!xC+0!sC$2HkO1Q!#CVF?7!|X&!s2$!|X%!sF/8G!sF,8G!sF%!#Ci/!#Cf3!vz%O2ei3k4DZ4!$#P$ki3l2D!s2%li3m4AmZ!$$6$mi3n4AmS!s4%ni3o3R!s[&oi3p3R!%5`$3pi3q2R!s?%!%0#$o!s>%!s8%i3r4AmZ'!s4$ri3s4AmS!s4%si3t3Hne!th$ti3u2W!{V%uo").
Qed.
End X.
End FXG.
