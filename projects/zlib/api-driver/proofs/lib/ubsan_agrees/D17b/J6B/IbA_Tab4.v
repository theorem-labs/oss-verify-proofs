(* reloc14 5167ad302cd6f30109f3a4d40036e770 *)
(* E24b, IbA_Tab4 (       ): inflateBack's TABLE arm after the order loop: the zero fill (lens[order[have]] = 0 up to
   19, have = 19), the code-length code's table (inflate_table(CODES, lens, 19, &next, &lenbits, work) with
   lencode = next = codes, lenbits = 7), and its return (BAD with "invalid code lengths set", or on to CODELENS). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbA_Tab1 IbA_Tab2.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_IbA_Tab4 () := KReplay.lz_vm "#$$]I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!tAG1I!uQ=Z00!t_25Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8PropExec4getrK!w>D1!w>>Z!vq/!tk-4True01C!t'@4BvWfC9!u8U2E1:SymEx2Expr2zw!v?9or!yJ@Z!xX4!s^%3and00C56Stdlib6ZArith6BinInt1Z2lt!s{@1!s`<3pow!sC<6modulo!tE>e!t#=add!vfZ6MemRel4cellC:!siU4D17b3D6U6Segs6u8s6u_segsK!|S;3nat!yL4!sE21!tYW8ZlibSpec6zmodel<InflateState3BAD!zLA;bv_unsignedC!y-8notK!~yC2!~$>N00!tQA5bv_eqK!~L;1!te86eq_ind!#3&9x00I!#3&U6CatSim6msteps!#3nbmkst!ysg7s6u_rom!t\W7CatExec6wbytes!#7h:?!s<26BvBase=Z_to_le_!sc$!#8o;4bool00!}BZ9!#5&$Tac6reg_in!z+<4lis!|S?!sF%1K!tvA2!yf88!yf%_r!sd,5Lists7ListDef6Forall02I!#3yY!u]%8sidecond!vN\!so+c_denot!w=d3mkEC!#4G;app!xGeNoVals!snd2F!y{e3F0'K!x1j1K!#AH?5Instr;branch_!sX&!#>7c4expr!so\!u:45!t`k2!t`k3!soa6region01I4!#>w%9micromega:ZM!s1';!#?4$!t,$!#EB3!#3Z20K!sr56VarMap1t!t88!sD,!sb75Tauto8GFormula07!sh6=Ring!t}+7!sQ'0C!su;5eK!#;X4!u@-uni!t\?4ki!{9%!t|D4K!t|L!su77EnvRing5PE!{0%!stC3Op2!#7}>!uO$1!v6<8B!t\&C!y#@CZ!sT$Checker_sound!#9AA1!sxA=!sx0C!y;<4f!#@X:5False!#8y[!#JM-e!#GRa<cell_read_at!{u@2!xbE2!#IK<mul!#JL<of_nat!sF<9mod_small!w36;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!#?i8!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#3[;3na!#58H8!sJF5!~hI5!yvE7!spI3!#IW_3rdn!#M0C1!#HARbytes_le_to_Z!{P<>pow_pos_nonneg!#3C7!#W4$!#U%<:pow!sf&!xs69SatDivModCZ_mod!sP&!s,&!~_@3!xZF6!x3E3!#HYB1!#Gh`9scs!#Gii=!t`%_of_rev!#R%73and!u$\!t8,7pins_ok!#=}<prod00I!#C\i0K!t7A!#>nF3!#:]evv!vYd8vb_go!#KNf8f!spk7rg!sp$I!#Fqg!#Paa7flat_ok!#Os<snd!t1a6sok!t0@fst!#60J>Riscv!sE+8store_ok!w[d>symex_!sv'!#6[2Peano2l!#6Y54Znat5Nat2Z6inj_le!#<LA7!#?n%!#A$<to!#A$?3sub!{5e!zC&!{5e;!vX&ound!#^9\J6B8IbA_Tab15itD_C!tgd4RVal!#Pf`9sym_state01!}ebsentry00K!smh!t\b!uN-!#3Fa3run!yYe!uK$!t_%!#3,;6length!#5Earegs!#36\!wL+_reg!#8Xechang!#Nd[!so-sr_pins!uMa5sr_i!#8;binv!v~d4s_pc!sia9mem!#Co_!v2+_log!#ng9x!#ng98eq_tra!wVc6sr_getC;!skU!#6S343FXG6tab_TR!#7L_6IbCtx68pcb_disp".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.

Local Ltac order_read :=
  lazymatch goal with
  | H : rod6_clear ?m |- exists bs, rdn s6u_segs ?m (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = arr_get order_a ?i =>
      apply (ib_order_read m a i _ H); [lia | unfold IB_ORDER; lia | reflexivity]
  end.

(* the zero fill's loop head, the table call, inflate_table's return, CODELENS' entry *)
Definition tab_Z : Z := (addr! (AddrU.f_inflateBack + 0x2f0)).
Definition tab_T : Z := (addr! (AddrU.f_inflateBack + 0x32c)).
Definition tab_TR : Z := (addr! (AddrU.f_inflateBack + 0x35c)).
Definition pcb_cl : Z := (addr! (AddrU.f_inflateBack + 0x5cc)).
Definition itZT_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x2f0)); (addr! (AddrU.f_inflateBack + 0x32c))] [].
Definition itIT_C : cfg := CFG [] [] [] [AddrU.f_inflate_table] [].
Definition itCL_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x5cc))] [].

(** the order loop ended with have = 19: straight to the call (s2 = have) *)
Lemma tab_zf_skip : forall (M : word -> option byte) (R : bvmap 5 word) (hv : Z),
  getr R 13 = zw 19 -> getr R 10 = zw hv -> 0 <= hv < 2 ^ 31 ->
  exists R', msteps s6u_segs (mkst R (zw tab_X) M s6u_rom) (mkst R' (zw tab_T) M s6u_rom)
    /\ getr R' 18 = zw hv /\ (forall q, reg_in q [10; 18]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R hv H13 H10 Hhv. unfold tab_X, tab_T. symex_pc_lit.
  symex s6u_segs itZT_C 10%nat [true] (@nil (option expr)) [(13, ELit 19); (10, EVar 32%nat)] [(32%nat, 2^31)]
    NoRegions [hv] NoVals F0 F0' (mkst R (zw (addr! (AddrU.f_inflateBack + 0x2d8))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** have = hn < 19: into the fill loop at j = hn *)
Lemma tab_zf_start : forall (M : word -> option byte) (R : bvmap 5 word) (hn hv : Z),
  getr R 13 = zw hn -> getr R 10 = zw hv -> getr R 14 = zw IB_ORDER -> getr R 11 = zw (hn - 1) ->
  1 <= hn <= 18 -> 0 <= hv < 2 ^ 31 ->
  exists R', msteps s6u_segs (mkst R (zw tab_X) M s6u_rom) (mkst R' (zw tab_Z) M s6u_rom)
    /\ getr R' 18 = zw hv /\ getr R' 13 = zw (2 * hn) /\ getr R' 14 = zw (IB_ORDER + 2 * hn)
    /\ (forall q, reg_in q [10; 11; 13; 14; 18]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R hn hv H13 H10 H14 H11 Hhn Hhv. unfold tab_X, tab_Z, IB_ORDER in *. symex_pc_lit.
  symex s6u_segs itZT_C 10%nat [false] (@nil (option expr))
    [(13, EVar 32%nat); (10, EVar 33%nat); (14, ELit AddrU.d_inflateBack__order); (11, EVar 34%nat)]
    [(32%nat, 19); (33%nat, 2^31); (34%nat, 18)]
    NoRegions [hn; hv; hn - 1] NoVals F0 F0' (mkst R (zw (addr! (AddrU.f_inflateBack + 0x2d8))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFT-ZS" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (13%bv : reg) as A; rewrite A; f_equal; lia|].
  split; [symex_reg HR (14%bv : reg) as A; rewrite A; f_equal; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** one trip of the fill: lens[order[j]] = 0; back to the head while j + 1 < 19, else have = 19 and on to the call *)
Lemma tab_zf_iter : forall (M : word -> option byte) (R : bvmap 5 word) (FR S j : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 13 = zw (2 * j) -> getr R 14 = zw (IB_ORDER + 2 * j) ->
  getr R 12 = zw (- (IB_ORDER + 1)) -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= j < 19 -> (S + 7176 <= FR \/ FR + 256 <= S) -> (S + 7176 <= AddrU.img_lo \/ AddrU.img_hi <= S) ->
  AddrU.img_hi <= FR -> rod6_clear M ->
  cell s6u_segs M (FR + 120) 8 (2 ^ 64 - (S + 169)) -> cell s6u_segs M (FR + 128) 8 (S + 168) ->
  (forall x : word, S + 156 <= bv_unsigned x < S + 160 -> M x <> None) ->
  (forall x : word, S + 168 <= bv_unsigned x < S + 206 -> M x <> None) ->
  let M1 := wbytes M (zw (S + arr_get order_a j * 2 ^ 1 + 168)) (Z_to_le_bytes 2 0) in
  exists R' pc' M', msteps s6u_segs (mkst R (zw tab_Z) M s6u_rom) (mkst R' (zw pc') M' s6u_rom)
    /\ (j + 1 < 19 -> pc' = tab_Z /\ M' = M1)
    /\ (j + 1 = 19 -> pc' = tab_T /\ M' = wbytes M1 (zw (S + 156)) (Z_to_le_bytes 4 19))
    /\ getr R' 13 = zw (2 * (j + 1)) /\ getr R' 14 = zw (IB_ORDER + 2 * (j + 1))
    /\ (forall q, reg_in q [10; 11; 13; 14; 15]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S j H2 H26 H13 H14 H12 HFR HFRa HS HS2 HSa Hj DfS OS OF Rod C120 C128 W140 WL M1.
  unfold tab_Z, tab_T, IB_ORDER in *. symex_pc_lit.
  pose proof (ib_order_range j Hj) as Hor.
  destruct (Z_lt_le_dec (j + 1) 19) as [Hc|Hc].
  - symex s6u_segs itZT_C 30%nat [false; false; true]
      [RVal (EVar 35%nat); RVal (ESub (ELit 18446744073709551447) (EVar 33%nat)); RVal (EAdd (EVar 33%nat) (ELit 168))]
      [(2, EVar 32%nat); (19, EVar 33%nat); (13, EMul (ELit 2) (EVar 34%nat)); (14, EAdd (ELit AddrU.d_inflateBack__order) (EMul (ELit 2) (EVar 34%nat)));
       (12, ELit (addr! (- (AddrU.d_inflateBack__order + 1))))]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 19); (35%nat, 19)]
      NoRegions [FR; S; j; arr_get order_a j] NoVals F0 F0'
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x2f0))) M s6u_rom) R' HR Hfr Hms.
    all: try side.
    all: try order_read.
    all: try (eapply ib_cell_read8; [exact C120 | lia | lia]).
    all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "LEFT-ZI1" G end.
    match type of Hms with ?T => idtac "HMS-ZI1" T end.
    exists R', (addr! (AddrU.f_inflateBack + 0x2f0)), M1. split; [symex_pc_lit; exact Hms|].
    split; [intros _; split; reflexivity|]. split; [intros E; lia|].
    split; [symex_reg HR (13%bv : reg) as A; rewrite A; f_equal; lia|].
    split; [symex_reg HR (14%bv : reg) as A; rewrite A; f_equal; lia|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
  - symex s6u_segs itZT_C 30%nat [false; false; false]
      [RVal (EVar 35%nat); RVal (ESub (ELit 18446744073709551447) (EVar 33%nat)); RVal (EAdd (EVar 33%nat) (ELit 168))]
      [(2, EVar 32%nat); (19, EVar 33%nat); (13, EMul (ELit 2) (EVar 34%nat)); (14, EAdd (ELit AddrU.d_inflateBack__order) (EMul (ELit 2) (EVar 34%nat)));
       (12, ELit (addr! (- (AddrU.d_inflateBack__order + 1))))]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 19); (35%nat, 19)]
      NoRegions [FR; S; j; arr_get order_a j] NoVals F0 F0'
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x2f0))) M s6u_rom) R' HR Hfr Hms.
    all: try side.
    all: try order_read.
    all: try (eapply ib_cell_read8; [exact C120 | lia | lia]).
    all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "LEFT-ZI2" G end.
    match type of Hms with ?T => idtac "HMS-ZI2" T end.
    exists R', (addr! (AddrU.f_inflateBack + 0x32c)), (wbytes M1 (zw (S + 156)) (Z_to_le_bytes 4 19)).
    split; [symex_pc_lit; exact Hms|].
    split; [intros E; lia|]. split; [intros _; split; reflexivity|].
    split; [symex_reg HR (13%bv : reg) as A; rewrite A; f_equal; lia|].
    split; [symex_reg HR (14%bv : reg) as A; rewrite A; f_equal; lia|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the call: lencode = next = codes (state + 1368), lenbits = 7; inflate_table(CODES, lens, 19, &next, &lenbits,
    work), ra = tab_TR *)
Lemma tab_tcall : forall (M : word -> option byte) (R : bvmap 5 word) (FR S : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 ->
  S mod 16 = 0 -> (S + 7176 <= FR \/ FR + 256 <= S) ->
  cell s6u_segs M (FR + 16) 8 (S + 1384) -> cell s6u_segs M (FR + 128) 8 (S + 168) ->
  cell s6u_segs M (FR + 32) 8 (S + 160) -> cell s6u_segs M (FR + 112) 8 (S + 136) ->
  cell s6u_segs M (FR + 24) 8 (S + 808) ->
  (forall x : word, S + 120 <= bv_unsigned x < S + 168 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw tab_T) M s6u_rom)
    (mkst R' (zw AddrU.f_inflate_table)
       (wbytes (wbytes (wbytes M (zw (S + 120)) (Z_to_le_bytes 8 (S + 1384))) (zw (S + 136)) (Z_to_le_bytes 4 7))
               (zw (S + 160)) (Z_to_le_bytes 8 (S + 1384))) s6u_rom)
    /\ getr R' 10 = zw 0 /\ getr R' 11 = zw (S + 168) /\ getr R' 12 = zw 19 /\ getr R' 13 = zw (S + 160)
    /\ getr R' 14 = zw (S + 136) /\ getr R' 15 = zw (S + 808) /\ getr R' 1 = zw tab_TR
    /\ (forall q, reg_in q [1; 10; 11; 12; 13; 14; 15]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S H2 H26 HFR HFRa HS HS2 HSa DfS C16 C128 C32 C112 C24 WS.
  unfold tab_T, tab_TR. symex_pc_lit.
  symex s6u_segs itIT_C 20%nat (@nil bool)
    [RVal (EAdd (EVar 33%nat) (ELit 1384)); RVal (EAdd (EVar 33%nat) (ELit 168)); RVal (EAdd (EVar 33%nat) (ELit 160));
     RVal (EAdd (EVar 33%nat) (ELit 136)); RVal (EAdd (EVar 33%nat) (ELit 808))]
    [(2, EVar 32%nat); (19, EVar 33%nat)] [(32%nat, 2^63); (33%nat, 2^63)]
    NoRegions [FR; S] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x32c))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFT-TC" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (13%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (14%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (15%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** inflate_table answered 0: on to CODELENS *)
Lemma tab_tret_ok : forall (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', msteps s6u_segs (mkst R (zw tab_TR) M s6u_rom) (mkst R' (zw pcb_cl) M s6u_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros M R H10. unfold tab_TR, pcb_cl. symex_pc_lit.
  symex s6u_segs itCL_C 5%nat [true] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrU.f_inflateBack + 0x35c))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|]. intros q. apply Hfr. destruct q; reflexivity.
Qed.

(** inflate_table answered 1 or -1: msg "invalid code lengths set", mode = BAD, a0 = have (s2), to the dispatch *)
Lemma tab_tret_bad : forall (M : word -> option byte) (R : bvmap 5 word) (FR S ZP rt hv : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 10 = zw rt -> getr R 18 = zw hv ->
  (rt = 1 \/ rt = -1) -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 ->
  0 < ZP < 2 ^ 63 -> ZP mod 8 = 0 -> 0 <= hv < 2 ^ 31 ->
  (ZP + 56 <= S + 8 \/ S + 16 <= ZP + 48) -> (ZP + 56 <= FR \/ FR + 256 <= ZP + 48) ->
  cell s6u_segs M (FR + 72) 8 ZP -> cell s6u_segs M (FR + 64) 8 BAD ->
  (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw tab_TR) M s6u_rom)
    (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrU.a_inflateBack_2))
                                   (zw (S + 8)) (Z_to_le_bytes 4 BAD)) s6u_rom)
    /\ getr R' 10 = zw hv /\ getr R' 11 = zw BAD
    /\ (forall q, reg_in q [10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  ltac2:(KReplay.run1z (kr_t_IbA_Tab4 ()) [] "#&LOp%1p%2p%3p%4p%5p%6p%7p%8p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;S1:Q10Q11Q15!sH%;O1S1<pB1000g002]Q!t:$3IS1=!t1$!t%&>O1S1?Q19O2S1@g003nS1AQ!s%-g004LS1BQ!t:$4fS1Cf5g005hS1DQ1?g006KS1E!s|/Fg006iS1Gg007ES1HQ1?Q1FO2dO3O2g007hS1If4O1O3Q!t%$Q1Cf6Q!sw$Q1EQ1=!s%$!uo$J!sz%KQ1GQ!sp&K!sp&Q!sk57!sk-2Q!uV%LO1S1M!sf-M!sf$S1N!si%3!si18!si1JO1S1OO1S1P!si-P!tQ-!sf$g008mS1Q!sn$Af5!se$!t$,A!vS$9GS1R!s=&!v#$9eS1Sg00:@S1Tg00:\S1Uf9O2Q1Tf9g00;:S1VQ1F!v4-!s%+!w4&W!s,%XO1S1YO1S1ZO2S1[O2O2!tI%g00;WS1\f:!sl$6O1S1]O2Q1UO3Q1SQ1TQ1Uf:!tC%:Q!sa/Q1\f;Q!sT6;!sT%;!sT4<!t2$!zl$^!s\,g00<7S1_!sa1!uO+!u2$`O2S1a!st%QQ1_g00<SS1bf>!wQ'!s%%!uf$!uj%cO2Q1bf?Q1^!s^%_!s5&!u#$!s`42!vU,O1S1d!s/'eO2!tE,!sh&cO2fA!sy+A!so-7!s[%fO1S1g!tO+!sj&g00=0S1hg00>3S1ifDQ1bfB!se-O!tD'j!sT$?@S1kQ!s%7g00?_S1l!sT%mO1S1nO1S1oO1S1pO1S1qO1S1rO1S1sf@O5Q1hQ1ifEQ1bfC!t@$7O1S1tO2Q1sg00@>S1uO5!{M$S!uO&C!u0$g00ASS1vQ18f0O2S1w!wj$Q1w!sJ&c!uT+B=S1x!x]$<fHf1O1g00BVS1yQ!#3{$zO3O1!#4#$i201xpB1120!tB0E!wu$Q!t31E!u#$dO1S1{!wU'!t6'If1O1Q!t%/!s|%g00C8S1|Q10f0O1Q10!sO%S!s^$0f2O1f1f0!}9'Q1vf3f!t$$vf3f1O2O3S1}!sx%!sI,2f1!sI%2f0O2!sc&0f3O1!sA$3!sV%S1~Q1}!sB&4O1!t$$3!#6p'CVf2!tJ%f0n20010!s#$12!s-%0i212b2pB0121i222b1!s2$2i231n!s1$3S20Q!uR5~!uq$1!s+$2!s+$3S21f0Q1!#4f$8!z%-=!s/1!s++!s%+!zJ'22!|b'!s$1S23Q1GO3S24Q1IQ23O1S25g00D:S26Q1AQ23O!~[+vQ18Q24!v[$!s1$5O2O3dO4i241HpB2124S27!#6h&!t{$!t/$Q1H!s2%O2dO3Q25O3S28g00DTS29Q19Q24!#9v$E0S2:Q1@!s%$Sg00EJS2;Q1ig00FNS2<p,2fxfJf1fKg00GPS2=O5Q!s>'0Q1I!~q42!vM3!v+=>O1S2?g00H\S2@Q2@fK!sx$bfG!~`%1g00I_S2AQ1s!t7'=!wU4!tF55!t@9!tF'BO2S2CO3!t;&H!#5F$1Q2AQ1oQ1uO2S2DO3S2EQ2=O5!#7O%!#:o&0!#:o&M!x;&FO2S2GQ1IfE!#:?$!sS7!#9f$>!tO%H!s`&IO2S2J!tU$uO1O3S2KQ10Q1?O1S2LQ1Bg00J\S2Mg00K<S2Nf0g00LDS2OQ2LQ2FQ!s/&Ig00LdS2PQ2LO1S2QO3!#;Y%MDS2RO3S2!tc-!}I$S2TQ1CfL!}o%!#3i&51q!{l$5O2O2S2UO2i262R'!|R$6O2i271b!s3$7Q20Q!|912>!uN&VQ2?Q!{8&>!{83V!{8,?!{8&!{3'W!{31>!{3->!{3&?O3S2XQ!{-&V!s+$!{%,Q!z|$!z_+KQ24fL!x3$S2Y!zv,f1Q!z-%L!xq,!z-$Q2CO3S2Z!s=&I!y0&S2[Q2DO3!x}4!xe%F!x&%\!tO$K!wW$!sG+!w'$M!w'/!v~%S2]!#7>$!vx'!vs&!#A%'E!#A%3EQ!#@|'!uj7!uV-Q2V!uW$ZQ2[!{<'E!|@1!#4r-Y!|37^O2S2_!uj0!uX%!uO&!zu$2^O1S2`O3S2aQ!uH3f?!u/&F!uA,g00MdS2b!x~$!s;%!s1$!zY'LQ2FO2Q1If0!u^;!u[&NQ24fOQ!#4?1!uo&@fO!x1&K!xH/!s:&L!~O+_!xB<I!~%'2a!x?6P!x?5!ur1i283H1!sA%8i292rt!sA$9S2c!ud,K!ud$S2d!#6G&!#EZ$2e!vG$NBS2fg00NcS2gg00OlS2hQ1ifMg00Q3S2ifLg00R8S2j!|y$OQ1AfK!s-&J!s-&G!s-&IQ2PQ1AO1!~y$3!t0$RUS2k!s0$S]S2lg00TaS2mO4S2nO3S2og00UfS2pQ2Rg00VoS2qg00WaS2r!t~/sQ2rQ1UO1O4S2tQ2OQ!u#$XjS2ug00Z3S2vQ!#Bv9!s%UsO1S2wO1S2xO1S2yO1S2zO1S2{O1S2|O1S2}O1S2~O1S30O1S31O1S32O1S33O1S34O1S35O1S36O1S37O1S38O1S39O1S3:O1S3;O1S3<O1S3=O1S3>O1S3?O1S3@Q1jQ1sQ!uG/!s@%AO1S3BO1S3CO1S3DO4S3E!v&+[<g00\ES3FQ3@Q1t!#;~0L!}-+3GO3S3HQ3FQ3DQ1eQ1cO3S3IO2S3!xA$2gQ2u!sj'!w?$!};$3KO4S3LQ2PQ2gO1O3S3MO3S3NO3S3OQ2Pg00]LS3PO1g00^8S3QQ!s3'XS3R!y1$g00_6S3S!s3+TS3Tg00`8S3U!s;'`cS3Vg00aBS3WQ3Wg00abS3Xg00bBS3YQ!sQ&Q3VQ!sG$Q!sB%fS3Z!#MU$cQS3[!~`-O2S3\g00d4S3]Q!sA&UO2S3^O4g00d[S3_O7O6g00e;!t-,XO2S3`g00e]f0f2Q26Q2Mg00fOS3aO2S3bQ1B!s9&of0f2O2Q3aO3dg00g!t4&f1O3O4S3ci2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<!#:r&!#4r&U!|U$h:S3d!~t%f0i2=7__arith!sZ$=!#HQ&Ag00hWS3eQ2nQ2sO2Q!s1&!|S&2S3fO3O1eQ!~N&!sC$tO4eQ2f!xo$oQ3EQ3Ng00i\S3g!sK%!#5D$jO2Q1sfIfIf8Q2b!~Y%!#6a%AfJf0O3i2>1zpB012>Q1AQ2P!xx$Q!y$,jgS3hQ1Af!tZ$iQ!y$&Q!xK9Q!xF'kES3j!t:$3O2S3kQ3]Q3kO4Q3_O7Q3`Q3c!v|%!vp%!vg%i2?4__x!#I#$?!tx,0f0O3pB112?f0fJO1!vb'\fI!#RJ$g00khS3lQ1^g00lES3m!~{%3nO2S3oO2S3pO2g00leS3qfIQ3pg00mHS3r!#MU&Uf!|h$sQ1T!sF$O2S3tO2Q1SQ!s;'!#S^$!t5$Q1^O2S3uO2S3vO2S3w!t,$n3S3xQ3sQ3t!s+$wg00n\S3y!s4$sQ26p-0Q3sO2!y;$oBS3z!u_$AQ1T!ub$!us$0!s4%!vj%ogS3{Q1Tf1f0O2O1i2@1y!sM$@!sS%S3|fIfI!#BE$fIO2Q3pQ3vg010ES3}!t-'!s%/V!t:0!s19V!sS&!s}$g010kS3~!td'11NS40Q1V!td&4O2i2A1m!sc$A!s+$3Q1FQ1F!#D+%1FO2Q3oQ3uQ!ta83l!taE!sJ$!ta+Q!t\'Q40Q3l!tW,!tR1^Q1^!tR'^O2S41Q3n!y?$122S42g012WS43!tY-mQ3m!tQ:43!tK'mf0O1!t;&0S44Q1sQ1^Q41O<S45OBOBS46O<O!#Fz$!|g1Q!|X,g0136S47!#6&813ZS48!|y9!}8>Q3^g014>S49!},,S4:!s[BkQ49g014eS4;!s7$!#5p$FO2S4<Q11!#DN$3!sv+=O7S4>Q1yQ3WO1Q!tw\5HS4?!tw/@!twFQ!tr%4<Q18O3S4A!sd&O7O8!#3h:!ws$!#3`$!#_V&0O2S4BQ1Tf0Q1[O2S4CO2S4D!~u,1O2S4E!}7$!#_@&tO2S4F!#Cl$!#C~'?f0fJf>O2!#4M$O4O3O6O8Q2:Q3Q!#Zc$4GQ4G!#E6&:Q4GO1S4Hg015oS4IQ1ifN!#Eo$Q3eQ2ifMQ!#CV-L!#C^1H!#Cf+!#CV0Q2kO3Q2lQ2mO4S4JQ3@O2S4!#8a$O1Q1sO4g0170Q4G!uw%L!#Jy&g017RS4Mf0O1Q3eQ4JQ3DO2O3O2i2B2bs!va$BO2!#:0/3E!#:00JQ3Mg018OS4N!vO$Z!#]$%U!yd&O!vz%!s?0[!vl-000!sH'!sV$Pg0197S4Qg019SS4R!s|%!#[|$!#[=$C2Ha!tk$CQ4PQ4Q!sf'!s}/12Cg01:7S4SfL!#cS%!xR$LO2S4T!sY']O2S4U!s4'\fN!s9$!tm2!uP&`O2Q!uE,`!uE,a!sV3!tc$!u0&`!u0,!u&7a!u&1Q4SfN!#`j%!t}$NO2S4V!sT'!s>+Q1\fP!#f1%!tJ1SfQ!ue/QO2Q!uW/S!uW7!#6i%!#>Q21:h!}:$hQ1Af2O2f1Q!#Db%O4S4W!#>`'!#5%;;FS4X!#30Sg01;jS4Y!tJ$!#?A$!#o~%2S4Z!#4Y&cO2S4[O3S4\Q!#3Y-!#3V@!s|&k!sl'gO2O3Q4?!s?&!t,,eO2S4]O3S4^!#3t'!#5U+!uKU!tH33GO2O3S4_!tK$^!u3I\!tx,!u9,t!so%`!#5kKi2D4__x!#:n$DQ!#;S%!#k~&1!vy&af0!y[&bf0Q!#kl&1!v8&bO!#l[/1!uF$S4cQ1bf2!#l8%!sB&2Q!#mz&1!#6M%d!#6M2!s+$Df0fQfSfAO3!#6U$i2E7__sat27!s7$Ei2F!s7&8!s7$Fi2G!s7&9!s7$Gi2H!s7%30!s7$Hi2I!s7&!#Dy$Ii2J!s7&!#7c$Ji2K!s7&!tE%K!uL+!#Ho%!#6P$e!uX$!s<-DO2S4f!ua0Q4f!ub'Q4e!w`%2!#6>2J!#6>0!#N{'Q!#IH0!#n0$Q2^Q2^f7!#IJ$Q2^!wq$B!s2%!#GR$012>!#?[4!}]%!#I:G!y^&2^O2S4gQ3]Q4g!#I5A!tQ+Q2^O3f!w2%=Q1\Q2^Q3pO2Q3q!s1%Q!#HD,!t1&hQ1T!sN'S4iO2Q1SQ!s<,vO2S4jO2Q3xQ4hQ4i!s+$jQ3y!s/$h!#H#%4h!}p$!#Gz<3|!tn%!#bq&^!#GS&Q!#C2%!vRC!#@rX!}X$g!~,IgQ49Q!#@\,!w5=!v?-!#?s$!w:'!#?a-!#?Y-4HQ!#?L04!yj%!#>Q%Q!#>E+Q!#>@0K!#>@$!#>:8LO4eg01<M!z|%O2O6O6O6S4kO6g01<nS4l!#Qr+!#W]$tQ3OO3O4S4meQ4mg01>6S4n!sB$!t%$NQ4JO3S4o!sX&3L!s/'!#XI&!#YH&Q2t!#X9+!s$%S4pf0O4Q!tF%NQ4JQ4pO4S4qeQ4qg01?ES4r!#_c+N!#ka&FQ1GO3O2S4sQ1IfMO1O3S4tQ!#l6-!sS+K!sS+uQ1IfL!sS%v!sS22FO2S4wQ2eO3S4x!sq9P!sq+y!#bP'S4zQ4QO2S4{O2S4|O2fHQ4rQ4vQ4|fG!s1$xQ4{f2!s1$zQ4QfEQ1GO4S4}O4O4O4!t;,!uF$!#E'%N!#E'/M!#E31I!#E;+!#E'?~Q3@O2!tw$50!t7-u!t7&4~Q2vQ3AO1S51!sO'2!sO-w!sO-s!sG%!sD-y!sm1BO1S53!sL&!v4$54!#6F$S55eQ55eg01?`S56Q4~fNQ2Og01@iS57!#>y$AIS58O2S59g01BRS5:Q1AQ58Q1FQ3@O4S5;Q2OQ59Q!s@,KQ51O4S5<!s@4MQ2sO4!s=4PQ53O4Q2PQ59!uf%=!zN&5>O3S5?eQ5?Q4r!}p$VQ1TfN!#K9$5@!#5F$!#K9'MO2S5AQ1TfM!sH&BO2S5C!sK0JO2S5DQ1TfJQ1aO2S5EO2S5F!sK&4TQ1TfL!sf&GO2S5H!vY&IO2S5JO!yO%VQ5@p-0Q!#Q\?!#CT9!#5e:4:g01C2!sB7f3O6S5KO7S5L!#Aq+@!#@,DL4__p!#[b$LS5M!u%&1SQ4Bf1O2S5NQ4E!#>~3LS5Of0Q1TfO!v$&PfOfE!#?4&!uos5KQ4=O7S5Q!uR,=!uRC!uJ'R!uJ+f1Q4CO2S5S!#Q,%[!#AQ5LS5T!uQ$Q1UfOO2S5U!uQ/O4Q4rQ5CQ5J!s/$AQ5BQ5MQ!v-$5@fNfC!sQ'Q5RQ!sr-NO2!sD/!so&FQ5I!s/$DQ5E!yGt@Q5K!#Gr-@!vSI!xt,!{z%0O!$,;$!xx7!xu%K!|:$fKf?!xr~!#WdO1Q1X!#YM-5V!v#-5V!v#Rf1!#Wr%!$7W%!yU$a!yU7f!#Si%fK!v-1!x^&HQ4QQ4rQ4TQ5G!yO,BfM!#H[+!yO2MO2!sD/O4Q1G!#:$$!#:&%!wm&g01CVS5WQ2ifO!#:+/N!#:41J!#:<+!#:+>5XQ3?O2S5Y!#T-$5Y!$;E'!tD,Q5WQ5XQ3AO2S5!#Vv%5Z!sO>BO2S5[!sO&[!vp+!sO5!}a$\!sO&\!sx'4Q!#:@$O2S5]eQ5]eg01D[Q5XQ2OQ57Q43Q1!t[$^Q5:!s4%Q3?Q1[!#9R%!s=/A!s=9BQ1a!s=6C!sT&PQ5^O1S5_!#AP'5`O2S5aeS5bQ5aQ1GQ4QeQ4Qeg01EeQ2ifP!wW0O!w_2K!wg,!wW>Q5_O2S5ceS5dQ5cQ4rg01FoS5eQ1ifRQ2ifQ!t50P!t=2L!tE,!xf@fQ5:g01H8S5gQ2MQ3HQ2RO4S5hO4S5iQ1SQ!tB'!sR$Q!sM&I!sM&jO4S5k!sM<FQ51Q1^Q1{O3S5l!s[&!tH$n!t&>3aO4S5oO4S5p!sM;5l!sM&qO4S5r!#=0%sO2S5tO2S5u!#=5$!#ZA%bfP!#PH%!#SF%P!#Q0$4FO2!#4n[!#<o,!#L-F!#VJ'!#4?N5N!u9&4d!#42:TfQ!|A$fQfG!#7:c!#<g,!#M}@!#YY$A!uJX!~]$4c!wD%!uJ9!#_L%!uJ/!#5Z%!x?&Q3eQ5f!#VF$5v!xK0Q5v!xL,O2eg01I?S5w!sV$HO2eQ2Mp-0g01JES5x!yg'hO3g01JbS5y!z,'g01KgS5z!sI-S5{O4Q!ss%5{O2n!$A8&20101eQ5ieQ4rQ5kQ5u!z?0N!#['$5|O2S5}!zE&N!#X%$4FO2S5~!zH~!zH0!#^&&4]O3S60!#<#&61!zYZbO2S6!x895PfO!#AA+S63!zX~!zX&!uT+[O3S64!zf0S65!ziWa!wh%66!uZ9U!uZ%S67!zh?DO2S68!xt%69!zk+68!xr,O2S6:e!yt&3I!zi+Q!zd,jO3Q!z_,Q!zZ,jO3S6;!zZ+6;!zZ6k!zZ%nQ5t!zZ0O!#x%$6<O2S6=!zZ&OQ1{!zZ'6>!zZ~!zZ8!#e^%!te$?O3S6@!x1+A!zeY!#dZ$!sw$BO2S6C!#6M:P!#6M$P!#J&+S6D!zv~!zv2!up&{O2S6EO3S6F!{%2G!{%V!us%!sz$H!xA&I!#6y=P!uv'S6J!{:>51O2S6K!vt&L!{:,K!yR,O2S6M!{:'5l!{:7m!{:;mO3S6N!{:,N!{:6n!{:%pQ5s!#Ur%5}Q5~!#E@%_!$7_%2S6OQ!$41%1LDS6P!t=%1IQ5|!#`N&3aO3S6QO2!xXY!#}aD61Q65!#|OH!#|0$62Q66!#{l3OfC!#{l&Q4rQ6OQ6QQ!#h|_4]!yz$[!#hqB6O!#dR&g01MDS6R!w|&|Q1sQ!#8+~!#8+/60Q!~s%S!#?lb1bQ4b!#xQ$!#?t8Q!#7{&Q3rg01NTS6TQ1kQ1l!yL%!{Y%!$9r&!{n$UQ3z!#Jh%6TQ3mQ1_g01NnS6V!s`,!sX&!$0#%!$<l'6W!$/-,!xBa3\Q4?Q6?!xBDU!#in+Q!$]e-O!#:J%X!$]h0Q6XQ3n!#NX$f=f1g01OPS6Y!s_,P!s_&Z!$Pl$f!uO$[O2S6\Q1TQ6[!sl$Z!sl$S6]O2S6^!}f%!sG2!#|y$O2S6_Q3xQ6\Q6^!sJ4!#n_,^O1S6`O2S6aO2Q3{Q6\O1!#o5@6[Q6[!wM&!tr%bQ6]Q6a!$5}81bQ!$7`D!$Mj$!$5}61b!$5}8S6cQ6ZQ6Z!tX'ZO2Q3nQ6`Q45OBO<O6f0O4Q6_!t%'!y02!#~wC!#q0W60!|n$Z!#9q'd!}TBZQ49Q6S!#q3+!#5gB!swI4O!#|uJ!s+$!#|m'!zO'0!zO&e!$d0$Tf1!yS$e!yw+!sQ&4b!$dt$Tf2Q4aO!#|?9!{<&3O2S6ffR!$,a$212=i2M3Hx!|[%MO2i2N2Hx!t`$N!y1%O8!#Zi&6:!s+$!#:2%Q!#:,,69O1g01P7S6gg01PWS6hQ1c!$SC%!#:D%O2O2e!#;z-3IO4!#<G4o!#<G:oO3S6i!#<G+i!#<G5p!#<G$r!#]^%1SQ6=Q6>!#<G+^!#?7%j!u;6<O1Q1o!#<B'k!#<B}AQ6G!#<BOCQ6I!#<B3PfE!#<B/jQ6k!#6~`6?Q4?Q6E!#6~Cj!#~&'!#<=&6<Q1oQ!#EK~!#EK/6@Q!$Ol+4O1S6lO2S6mO3S6n!#<Pe6BQ6l!#<P=!#E9%Q3rQ!#<K-o!#<K0!tc%o!#<K4Q!#<F56W!v`$l!#6N&!sb$p!#<Aim!xADo!#<A9!$8l$S6q!#<A2q!uA$oO1S6r!#<I%<f1Q!#<D-Q!sb&s!#:F%t!#;M,sQ6rO2S6uO2S6v!#<:%!sG2l!#<:&wQ3xQ6tQ6v!sJ3!#:c,6lO1S6xO2S6y!#<:%tO!#<:G6bQ6uQ6y!#</_6c!u&$s!x-'sO2Q6rQ6xQ42Q!$JKK4!xs&6pO<!#<4-wQ!#<4~!#<43@!#<41z!#;;Gn!#<4L!swIF!#<4d!z?${!#<40{!yq+!sQ&6B!#<4+6H!#<4;6ffS!#<&+!s+$M!#AL%!#;u4M!s+$!#9`6LO1Q6gQ6hQ1{!#=f$!#;k;5l!#;k6q!#;k:qO3S6|!#;k+|!#;k5re!#qZ,O4g01Q4!sq+!#ne$!st$O2S6}Q5hQ2OQ6}Q5j!s/'m!s/'o!s/'qQ2PQ6}!#kz+O3S6~O4S70eS71Q70g01R>S72p,2fxQ1ig01SKS73Q33Q2OQ2MQ2RQ2PQ2!$0O$74Q2OQ1:Q58O1g01TWS75Q3DO1!s>-Q75Q3KO1S76!s<06Q2P!s4'!ta'S77Q5>Q5`Q6~fR!#n%%Q!#nI1M!#nQ+!#nA0S78Q2k!#nB$Q23Q25fSQ2=g01U]Q2rQ2>O1S79!v\$8Q2v!#8#$!s4,!#88$!s9+3@!sB-n!sP0o!s40p!s40q!s40r!s40s!s4/2w!s4+53!tB'K!sF-z!sT0{!s40|!s40}!s40~!s4/30!t455!sF/3!sT04!s405!s406!s407!s408!s409!s40:!s40;!s40<!s40=!s40>O1Q2P!y7%3!s$aS7:!$3A$VgS7;g01WnS7<!#sK&oQ3K!#wS$7;Q7<!$k\&!$k@$B!~U$2PQ7;!tV%S7=Q1kQ3C!t{&!#xs1!%%b:!s%~!s%Xf!$x`4!s$?S7>!sKE!s$AS7?O1S7@!#|47!s=8BQ1EQ!tG$!#|96!sY71l!wH&7?!tA%A!sJ6!#CY%!sB8m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=82w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=830!s=9!wM932!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=%!$+c+!s$c!t0$gQ3H!s/'I!s/&5l!s87PQ5!$HZ%S7B!sh-7!sG$gO2S7CQ!$%~$!s|%3IO!#68$CO1O3Q7B!sU'!s%%8Q1AO2S7DQ43O2S7EQ58O2S7FQ5:Q!s4$!s/$DQ43!s}$8!u|$@Q1tO4!#jv%!#7]&!sYDj!sY+D!tb&F!#9L%9S7GQ4pQ26Q57g01Y5S7HQ3Q!$K?$2S7I!sy$!s9+Q!sU$O4S7JO2Q1BQ7Ig01Z?S7KQ1iQ!#Ac$3aQ74Q77g01[AS7LQ23!#@g$g01\NQ1AQ7!ua$MQ6~O5Q!$LU&8Q7JO3dQ3bQ26Q19Q25O2S7Nf4f3!%@l%L!%/V-g01\nS7OQ2ifS!$1-/!#As2!$2E&PQ!$1-?7Pg01^4Q7GO1S7Qf0O3S7RQ1SQ2L!#GI%!%9X$1_9S7Sg01`BS7TQ5>g01aKS7UO2Q7QO2O2Q2RO3S7V!$Io%!%/{$U!%D2%7W!#I0$i2O1rpB112O!uE%bOS7XQ1ifTQ7PQ7GO4!%221SQ25fTQ!%?K43eQ!u4$cT!u4&Y!%>\$1dWS7ZQ7PfTg01e_!sD&[!%25'O2S7\O2O2i2P1RpB012PO2!%3]/!w$%T!w$0S!w02O!w8,!w$@]Q!vv'^!vv&!vB2V!vB'_!#LL,O!tU$!v8$UQ7]!v87TQ25fU!v8:]Q!v-%Q7ZQ7]fUQ!uw2`O!%4H&P!%6O=UQ24fV!%6O;V!%6;%R!%6O5S!#MY%!%6O>PO!%6O>W!%6OBS7af0!wx0V!wx0U!s-&T!|&2S!wxBb!wx+c!wx9X!wx'd!wx9WQ7b!wx7VQ25fW!wx:b!wx/bfW!wx3!$bh%!ua'W!ua0V!ui2R!uq,!ua@fQ7Qf1O3S7g!ua31C!%O$$Q1CfY!ug'h!ug9XQ7f!ug7WQ25fX!ug11!ug'f!ug/ffX!ug3i!}K2!t%1YQ24fZ!zY<!%C5&V!zY6W!zYFT!zY@[!zYEjf0!wp&Y!wp0X!s-&W!z[2V!wp@Q7Qf3O3S7k!wm66!wm'\!wm'l!wm9[Q2ifZ!t]0Y!te2U!tm,!yO@m!x]7ZQ25f[!wZ14!x]'m!x]/mf[!x]3n!{D%!uR27!uR']!uR'o!uR9\Q2!uW$!uR-Z!uZ2V!ub,!uR@p!uR7[Q25f\!uR15!uR'p!uR/pf\!uR3q!{/>]Q24f^!{/<^!zs&Z!{/6[!{/FX!{/@_f1O2S7r!{2Asf0!w^39!w^$7rO3S7t!wX9_Q2if^!wX0]!s-&\!w`2[!wXBu!wX7^Q25f_!vW18!wX'u!wX/uf_!wX1!ts,`Q2!tx$!ts-^!t{2Z!u',!ts@v!ts7_Q25f`!ts19!ts'v!ts/vf`!ts/!yH>aQ24fb!yH<b!y4&^!yH6_!yHF\!yH@c!#5QBf0!vy&bQ2ifa!vy0`!s-&_!xv2^!#5SA!vv5bQ25fc!uz1<Q!$j9'b!tE0a!tM2]!tU,!x@@w!wf/wfc!wf1!t^0cQ25fd!sB$S7x!s=+=Q2?!w]&!%O7$bf`!w]6a!w]6S7y!#n>'!t:%!s~0!ua+c!ua0b!ui2^!uq,!ua@zQ79!ua+zfdQ7=!ua;dQ25fe!wA1>!u^,e!uJ,!u^4b!u^6!y`%ef0O1Q7yQ27Q2!%E{$9Q25!s+$!tL0ff0fg!tK1@!tK,g!t7&c!tK6d!tK80127f1Q24f0O6!t:2eQ24ff!t;1?!t;,f!uL,!t;4c!|w72WQ2X!uR'?!uR5hQ24fi!y[&{!s=+Bf0!t@&i!t+&e!t@6f!t@/S7|!uX4V!uX6gQ24fh!uX1A!#3Q+h!vY,!t>4e!uX6g01fc!#4e:iQ24fj!t:1!#4e,j!u>,!t:4g!#4eEd!#4e?k!#4e@fBQ4r!|u'!w@-Q2VQ!vi+!t@,1CfB!%]+'cO1O3S7}!sE3IO2Q2`O3S7~!t_01CfD!#@d&j!te5S80O2S81O2f0Q4rQ7}Q81g01g=S82!t++1NQ2LeS83O2S84!~l,h!~l0g!s-&f!s-&c!s-&e!~lA85g01g[S86Q7:Q83!vH$1!ub&f>Q8!$>o&9!uv'2O6!uT&!t[$!v2%!{P&!wb%!s0$BQ19f0Q1IfeO1!zZ'!sp,dO!v5&C!v{$f0O6i2Q1ApB212Q!v'$~Q80Q!u~/DQ1?Q2H!%~w+2H!&#b$87!v@%8O2S8!#<a&85Q!uK&8!uK&2`f>Q88!uG+2`O2S8:!uF,!s9$!uB'2`!u>/2`!u:+8:!u-&I!u-%!u%%f:!#wv&i2R3Hms!s=$R!s+$4!s2/i2S4__r!#|6$S!sz$Ri2T4Hinv!s4$!%O[%n211100001012!#y8%!sF$4S8;i2U3Hfr!s6$U!sVCi2V2H!#XL$V!sRC!|2&!sL&0!sL-!%vl$i2W1e!u1$Wi2X4Hsok!s4$Xi2Y3Hfb!s3$Yi2Z3Hv!s3%Zi2[5Hpin!v0%[i2\4Hsc!$-j$\i2]3Hs!v'%]!tK$8fGf0fCO7!t_%!%wV$!%go&!%ix+!$@~$!s6%Q!%e+'!%dz%!sM&1S8<O3!%6b+2pQ2RQ2qQ!%cF%=!s%~!s%uYO1!s$~!s$<S8=O1S8>!%fc,8?Q3OQ!$5+CT!$-uT!$8a$8=O2Q3]Q3!%BP'6!$5M;!y1$Q8=!&/C$!%_e+!sE$!%_Z+Q!%=C$8>O2Q!%_E58?O4eQ4kO6Q!%4g3!ud$O3O4S8@eQ8@Q!%4b$!%4UF8?Q!%4U28A!%4U28AO4S8BeQ8BQ4rQ!%4%$!%3Z-4wQ8<O3S8CQ4{O2S8D!%2v,8D!%2v$!sC$f2Q!%2f-!%1[$!%18;r!|7/EO!%0w$!%0r'8FeQ8FeQ!%0m+Q59Q!%0B+!%0168EO4Q!%/h'8GO3S8HeQ8HQ!$ti$!$s`$71Q70Q!$,a+!#jw%74Q77Q8G!$+R'!$'z8Q7GQ8AQ26Q!#l,6!vk%I!#l,&Q!#l$6Q!#k{$!t8%!#kn48I!#kn%!#kc<Q!#jW5Q7SQ7TQ8GQ!#jH38JQ!#j4&!#S@%!#hd$pB!#h_6!#gb&8JQ!#gN1!#fI/!#d@-c!sY-!#c/0!#b&,g!sK-!#`k07iO2Q!#]]$k!sK-!#\I0!#ZT,8JQ!#Z:17qQ!#V9&8JQ!#U}18;!#:FH!#:@h!#:;$!#:3$!#:+$!#9}$!#9t$!#9l$!#9e@!&3%'102!t,$!s'$!#TT=JQ24fK!#Fm6!&+q'2U!#S=+eQ2?!#>w'4Q25!s3/!t3<HQ1Ig01h`O1fI!t:3!sA$j1O!&$h&I!#Gt%E!#H05F!#H0'!&$b6!&-4$!&Bk%CO!&-P487!sB$!&-2%!{j2!&,g$1N!s/&87Q!&,c&!{p$Q!#Hv-J!#V]Bei2^2WM!s5$^i2_2WZ!s2$_i2`4Cbad!s4$`i2a2C!s@%ai2b2D!sg%bi2c2D!%93$ci2d3Hh!#B>$di2e3HZ!%\#$ei2f2H!sd%fi2g3HS!s?%gi2h2H!#B~$hi2i4HFR!s@%ii2j3HF!#B/$ji2k3H!%}u%ki2l3H18!s3$l!s+$8i2m3H26!s3$mi2n2H!tm%ni2o2!t`&o!s+$9i2p2ZP!s2$pi2q1!tK%qi2r2!t<&!#Cw$Pi2s1!v5%so").
Qed.
End FXG.
