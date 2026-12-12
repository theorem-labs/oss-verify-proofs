(* ZIB_P, IbA_Tab4p (mmap-port): the P twin of              (       ), re-cut on the plain image's code: TABLE after
   the order loop (+0x478): the zero fill (lens[order[have]] = 0 up to 19 in the loop at +0x490, have = 19 at +0x4b0;
   a1 = have + 1, a2 = &order[have], a4 = 19), the code-length code's table (+0x4b4: lencode = next = codes, lenbits = 7;
   inflate_table(CODES, lens, 19, &next, &lenbits, work) at +0x4e0) and its return +0x4e4 (BAD with "invalid code
   lengths set" through the message tail +0x124, or on to CODELENS at +0x54c). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbA_Tab1p IbA_Tab2p.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_IbA_Tab4p () := KReplay.lz_vm "#$$^I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!tAG1I!uQ=Z00!t_25Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8PropExec4getrK!w>D1!w>>Z!vq/!tk-4True01C!t'@4BvWfC9!u8U2E1:SymEx2Expr2zw!v?9or!yJ@Z!xX4!s^%3and00C56Stdlib6ZArith6BinInt1Z2lt!s{@1!s`<3pow!sC<6modulo!tE>e!t#=add!vfZ6MemRel4cellC:!siU4D17b2DP5DPImg5psegsK!|N;3nat!yG4!sE21!tTW8ZlibSpec6zmodel<InflateState3BAD!zGA;bv_unsignedC!y%8notK!~tC2!}{>N00!tQA5bv_eqK!~G;1!te86eq_ind!~}:x00I!~}V6CatSim6msteps!#3ibmkst!yn\3D6P6Segs6p7s6p_rom!t\W7CatExec6wbytes!#7c:?!s<26BvBase=Z_to_le_!sc$!#8j;4bool00!}=Z9!#4}$Tac6reg_in!z+<4lis!|S?!sF%1K!tvA2!yf88!yf%_r!sd,5Lists7ListDef6Forall02I!#3tY!u]%8sidecond!vN\!so+c_denot!w=d3mkEC!#4G;app!xGeNoVals!snd2F!y{e3F0'K!x1j1K!#AC?5Instr;branch_!sX&!#>2c4expr!so\!u:43!soa6region!uOm2!uOk5I4!#>r%9micromega:ZM!s1';!#?/$!t/$!#E=3!#3Z20K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula07!sh6=Ring!t}+7!sQ'0C!su;5eK!#;X4!u@-uni!t\?4ki!{9%!t|D4K!t|L!su77EnvRing5PE!{0%!stC3Op2!#7}>!uO$1!v6<8B!t\&C!y#@CZ!sT$Checker_sound!#9AA1!sxA=!sx0C!y;<4f!#@X:5False!#8y[!#JH-ed!#Gj;>pow_pos_nonneg!tX8!#LD$!#J9<:pow!sf&!u_69SatDivModCZ_mod!sP&!s,&!|k@3!sD@2!zmF8!sJF6!zfE3!sIE2!{1I3!#Kw`<cell_read_at!#M/<mul!#N0<of_n!sc>9mod_small!x;6;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!#CR8!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#7D;3na!#8yH5!yzI5!zlE7!#LM_3rdn!#O~C1!#K7Rbytes_le_to_Z!#HYB1!#Gh`9scs!#Gii=!t`%_o!{o$!#R%73and!u$\!t8,7pins_ok!#=}<prod00I!#Bmi0K!t7A!#>nF3!#:]evv!vYd8vb_go!#KNf8f!spk7rg!sp$I!#HSg!#Paa7flat_ok!#Os<snd!t1a6sok!t0@fst!#3:J>Riscv!sE+8store_ok!w[d>symex_!sv'!#AF2Peano2l!#AD54Znat5Nat2Z6inj_le!#8cA7!#<,%!#=?<to!#=??3sub!{5e!zC&!{5e;!vX&ound!#^9[4J6BP9IbA_Tab1p5itD_C!tid4RVal!#Pj`9sym_state01!}gbsentry00K!smh!t\b!uN-!#3Ha3run!y[e!uK$!t_%!#3/;6length!#5Garegs!#38\!wL+_reg!#8Zechanged!soesr_pins!uMa5sr_i!#8=binv!v~d4s_pc!sia9mem!#Cq_!v2+_log!#ni9x!#ni98eq_tra!wVc6sr_getC;!skU!#6U44p3FXG6tab_TR!#7P`7IbCtx6p8pcb_disp".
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
  | H : rod6p_clear ?m |- exists bs, rdn DPImg.psegs ?m (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = arr_get order_a ?i =>
      apply (ib_order_read m a i _ H); [lia | unfold IB_ORDER; lia | reflexivity]
  end.

(* the zero fill's loop head, the table call, inflate_table's return, CODELENS' entry *)
Definition tab_Z : Z := (addr! (AddrP.f_inflateBack + 0x47c)).
Definition tab_T : Z := (addr! (AddrP.f_inflateBack + 0x4a0)).
Definition tab_TR : Z := (addr! (AddrP.f_inflateBack + 0x4d0)).
Definition pcb_cl : Z := (addr! (AddrP.f_inflateBack + 0x500)).
Definition itZT_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0x47c)); (addr! (AddrP.f_inflateBack + 0x4a0))] [].
Definition itIT_C : cfg := CFG [] [] [] [AddrP.f_inflate_table] [].
Definition itCL_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0x500))] [].

(** the order loop ended with have = 19 (a1): straight to the call (state + 140 already holds 19) *)
Lemma tab_zf_skip : forall (M : word -> option byte) (R : bvmap 5 word),
  getr R 11 = zw 19 ->
  exists R', msteps DPImg.psegs (mkst R (zw tab_X) M s6p_rom) (mkst R' (zw tab_T) M s6p_rom)
    /\ (forall q, reg_in q [10; 14]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R H11. unfold tab_X, tab_T. symex_pc_lit.
  symex DPImg.psegs itZT_C 10%nat [true] (@nil (option expr)) [(11, ELit 19)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrP.f_inflateBack + 0x468))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFT-ZK" G end.
  exists R'. split; [exact Hms|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** have = hn < 19 (a1; a2 = order's base): into the fill loop at j = hn (a2 = &order[hn], a1 = hn + 1) *)
(* zlib 1.4 (                 , STATEMENT EDITS in this text, read off inflateBack + 0x468 .. + 0x4d8): the fill
   loop's bound 19 is s9 (set at the arm's entry; 1.3.1 set a4 = 19 here), so tab_zf_start has no `a4 = 19` part;
   inflate_table's &next argument comes from s0 = state + 160 (`mv a3,s0`; 1.3.1: the frame cell 48(sp)), &lenbits
   from 48(sp) and work from 40(sp) (1.3.1: 40(sp), 32(sp)) *)
Lemma tab_zf_start : forall (M : word -> option byte) (R : bvmap 5 word) (hn : Z),
  getr R 11 = zw hn -> getr R 12 = zw IB_ORDER -> 1 <= hn <= 18 ->
  exists R', msteps DPImg.psegs (mkst R (zw tab_X) M s6p_rom) (mkst R' (zw tab_Z) M s6p_rom)
    /\ getr R' 12 = zw (IB_ORDER + 2 * hn) /\ getr R' 11 = zw (hn + 1)
    /\ (forall q, reg_in q [10; 11; 12]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R hn H11 H12 Hhn. unfold tab_X, tab_Z, IB_ORDER in *. symex_pc_lit.
  symex DPImg.psegs itZT_C 10%nat [false] (@nil (option expr))
    [(11, EVar 32%nat); (12, ELit AddrP.d_inflateBack__order)] [(32%nat, 19)]
    NoRegions [hn] NoVals F0 F0' (mkst R (zw (addr! (AddrP.f_inflateBack + 0x468))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFT-ZS" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (12%bv : reg) as A; rewrite A; f_equal; lia|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** one trip of the fill: lens[order[j]] = 0; back to the head while j + 1 < 19, else have = 19 and on to the call *)
Lemma tab_zf_iter : forall (M : word -> option byte) (R : bvmap 5 word) (S j : Z),
  getr R 19 = zw S -> getr R 24 = zw (S + 168) -> getr R 12 = zw (IB_ORDER + 2 * j) -> getr R 11 = zw (j + 1) ->
  getr R 25 = zw 19 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= j < 19 -> (S + 7176 <= AddrP.img_lo \/ AddrP.img_hi <= S) -> rod6p_clear M ->
  (forall x : word, S + 156 <= bv_unsigned x < S + 160 -> M x <> None) ->
  (forall x : word, S + 168 <= bv_unsigned x < S + 206 -> M x <> None) ->
  let M1 := wbytes M (zw (S + arr_get order_a j * 2 ^ 1 + 168)) (Z_to_le_bytes 2 0) in
  exists R' pc' M', msteps DPImg.psegs (mkst R (zw tab_Z) M s6p_rom) (mkst R' (zw pc') M' s6p_rom)
    /\ (j + 1 < 19 -> pc' = tab_Z /\ M' = M1)
    /\ (j + 1 = 19 -> pc' = tab_T /\ M' = wbytes M1 (zw (S + 156)) (Z_to_le_bytes 4 19))
    /\ getr R' 12 = zw (IB_ORDER + 2 * (j + 1)) /\ getr R' 11 = zw (j + 2)
    /\ (forall q, reg_in q [10; 11; 12; 13]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S j H26 H23 H12 H11 H14 HS HS2 HSa Hj OS Rod W140 WL M1.
  unfold tab_Z, tab_T, IB_ORDER in *. symex_pc_lit.
  pose proof (ib_order_range j Hj) as Hor.
  destruct (Z_lt_le_dec (j + 1) 19) as [Hc|Hc].
  - symex DPImg.psegs itZT_C 20%nat [true] [RVal (EVar 34%nat)]
      [(19, EVar 32%nat); (24, EAdd (EVar 32%nat) (ELit 168));
       (12, EAdd (ELit AddrP.d_inflateBack__order) (EMul (ELit 2) (EVar 33%nat))); (11, EAdd (EVar 33%nat) (ELit 1));
       (25, ELit 19)]
      [(32%nat, 2^63); (33%nat, 19); (34%nat, 19)]
      NoRegions [S; j; arr_get order_a j] NoVals F0 F0'
      (mkst R (zw (addr! (AddrP.f_inflateBack + 0x47c))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: try order_read.
    all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "LEFT-ZI1" G end.
    exists R', (addr! (AddrP.f_inflateBack + 0x47c)), M1. split; [symex_pc_lit; exact Hms|].
    split; [intros _; split; reflexivity|]. split; [intros E; lia|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; f_equal; lia|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
  - symex DPImg.psegs itZT_C 20%nat [false] [RVal (EVar 34%nat)]
      [(19, EVar 32%nat); (24, EAdd (EVar 32%nat) (ELit 168));
       (12, EAdd (ELit AddrP.d_inflateBack__order) (EMul (ELit 2) (EVar 33%nat))); (11, EAdd (EVar 33%nat) (ELit 1));
       (25, ELit 19)]
      [(32%nat, 2^63); (33%nat, 19); (34%nat, 19)]
      NoRegions [S; j; arr_get order_a j] NoVals F0 F0'
      (mkst R (zw (addr! (AddrP.f_inflateBack + 0x47c))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: try order_read.
    all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "LEFT-ZI2" G end.
    exists R', (addr! (AddrP.f_inflateBack + 0x4a0)), (wbytes M1 (zw (S + 156)) (Z_to_le_bytes 4 19)).
    split; [symex_pc_lit; exact Hms|].
    split; [intros E; lia|]. split; [intros _; split; reflexivity|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; f_equal; lia|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the call: lencode = next = codes (state + 1368), lenbits = 7; inflate_table(CODES, lens, 19, &next, &lenbits,
    work), ra = tab_TR; the four addresses come from the frame (56, 48, 40, 32), lens from s7 *)
Lemma tab_tcall : forall (M : word -> option byte) (R : bvmap 5 word) (FR S : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 24 = zw (S + 168) -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> (S + 7176 <= FR \/ FR + 240 <= S) ->
  cell DPImg.psegs M (FR + 56) 8 (S + 1384) -> getr R 8 = zw (S + 160) ->
  cell DPImg.psegs M (FR + 48) 8 (S + 136) -> cell DPImg.psegs M (FR + 40) 8 (S + 808) ->
  (forall x : word, S + 120 <= bv_unsigned x < S + 168 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw tab_T) M s6p_rom)
    (mkst R' (zw AddrP.f_inflate_table)
       (wbytes (wbytes (wbytes M (zw (S + 120)) (Z_to_le_bytes 8 (S + 1384))) (zw (S + 136)) (Z_to_le_bytes 4 7))
               (zw (S + 160)) (Z_to_le_bytes 8 (S + 1384))) s6p_rom)
    /\ getr R' 10 = zw 0 /\ getr R' 11 = zw (S + 168) /\ getr R' 12 = zw 19 /\ getr R' 13 = zw (S + 160)
    /\ getr R' 14 = zw (S + 136) /\ getr R' 15 = zw (S + 808) /\ getr R' 1 = zw tab_TR
    /\ (forall q, reg_in q [1; 10; 11; 12; 13; 14; 15]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S H2 H26 H23 HFR HFRa HS HS2 HSa DfS C56 C48 C40 C32 WS.
  unfold tab_T, tab_TR. symex_pc_lit.
  symex DPImg.psegs itIT_C 20%nat (@nil bool)
    [RVal (EAdd (EVar 33%nat) (ELit 1384)); RVal (EAdd (EVar 33%nat) (ELit 136)); RVal (EAdd (EVar 33%nat) (ELit 808))]
    [(2, EVar 32%nat); (19, EVar 33%nat); (24, EAdd (EVar 33%nat) (ELit 168)); (8, EAdd (EVar 33%nat) (ELit 160))]
    [(32%nat, 2^63); (33%nat, 2^63)]
    NoRegions [FR; S] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x4a0))) M s6p_rom) R' HR Hfr Hms.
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
  exists R', msteps DPImg.psegs (mkst R (zw tab_TR) M s6p_rom) (mkst R' (zw pcb_cl) M s6p_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros M R H10. unfold tab_TR, pcb_cl. symex_pc_lit.
  symex DPImg.psegs itCL_C 5%nat [true] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrP.f_inflateBack + 0x4d0))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|]. intros q. apply Hfr. destruct q; reflexivity.
Qed.

(** inflate_table answered 1 or -1: msg "invalid code lengths set" (+0x4e8), mode = BAD through the message tail
    (+0x124), a0 = mode, to the dispatch *)
Lemma tab_tret_bad : forall (M : word -> option byte) (R : bvmap 5 word) (FR S ZP rt : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 27 = zw ZP -> getr R 10 = zw rt ->
  (rt = 1 \/ rt = -1) -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 ->
  0 < ZP < 2 ^ 63 -> ZP mod 8 = 0 ->
  (ZP + 56 <= S + 8 \/ S + 16 <= ZP + 48) -> (ZP + 56 <= FR \/ FR + 240 <= ZP + 48) ->
  cell DPImg.psegs M (FR + 96) 8 BAD ->
  (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw tab_TR) M s6p_rom)
    (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrP.a_inflateBack_4))
                                   (zw (S + 8)) (Z_to_le_bytes 4 BAD)) s6p_rom)
    /\ getr R' 10 = zw BAD
    /\ (forall q, reg_in q [10]%bv = false -> getr R' q = getr R q).
Proof.
  ltac2:(KReplay.run1z (kr_t_IbA_Tab4p ()) [] "#&0Yp%1p%2p%3p%4p%5p%6p%7p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;S1:Q10Q11Q15!sH%;O1S1<pB1000g002]Q!t:$3IS1=!t1$!t%&>O1S1?Q19O2S1@g003nS1AQ!s%'g004LS1BQ!t7$4fS1Cf4g005hS1DQ1?g006KS1E!sy/Fg006iS1Gg007ES1HQ1?Q1FO2dO3O2g007hS1If3O1O3Q!t%$Q1Cf5Q!sw$Q1EQ1=!s%$!ul$J!sz%KQ1GQ!sp&K!sp&Q!sk56!sk42!s+$!th&LO1S1M!s2%N!sx-N!sx=7!sx-2Q1>!sc%O!sc-O!sc$S1P!sf-g008mS1Q!sn$Af4!se$!t$,A!vb$9GS1R!s=&!v6$9eS1Sg00:@S1Tg00:\S1Uf8O2Q1Tf8g00;:S1VQ1F!uV-!s%+!uY&WO1S1X!s2%YO1S1ZO2S1[O2O2!tI%g00;WS1\f9!sl$6O1S1]O2Q1UO3Q1SQ1TQ1Uf9!tC%9Q!sa/Q1\f:Q!sT6:!sT%:!sT4;!t2$!zx$^!s\+Qg00<7S1_g00<SS1`f<!v}'!s%%WO1!s$%S1aO2Q1`f=Q1^!t$%_!s5&!tS$!s`4!xO$b!sa%cO1S1dO2!s^%Q!sa,aO2f?!sr+?!sh12Q!v\%!tO'e!tO+!sq&g00=0g00>3S1ffBQ1`f@!si'c!sZ%g!sL$?;S1hQ!s%7g00?ZS1i!sT%jO1S1kO1S1lO1S1mO1S1nO1S1oO1S1pg00@9S1qO5!zP$S!u,&@!t_$g00ANS1rQ18f0O2S1s!wP$Q1s!sJ&a!u'+B8S1t!w`$<fEf1O1g00BQS1uQ!#32$vO3O1!#36$i201xpB1120!tB0B!wL$Q!t31B!us$bO1S1w!w3'!t6'Ff1O1Q!t%/!s|%g00C3S1xQ10f0O1Q10!sO%S!s^$0f2O1f1f0!|<'Q1rf3f!t$$rf3f1O2O3S1y!sx%!sI,2f1!sI%2f0O2!sc&0f3O1!sA$3!sV%S1zQ1y!sB&4O1!t$$3!#6#'CQf2!tJ%f0n20010!s#$12!s-%0i212b2pB0121i222b1!s2$2i231n!s1$3S1{Q!uR5z!uq$1!s+$2!s+$3S1|f0Q18Q1D!s+$!zF/=!s/-=!s842Q1JO1S1}!zi,!s$5S1~Q1GO3S20Q1IQ1~O1S21g00D5S22!vS$~!}c,rQ18Q20!v`$!s1$!w,$dO4i241HpB2124S2!#5p'!u$%~!#5^&8!sr$dO3Q21O3S24g00DOS2!zs$!y]$g00DkS26Q1@!s%$Sg00EES27Q1fg00FIS28p,2fxfGf1fHg00GKS29O5Q!s>'!u<%E!v71=!vR1!s;/!v;A2:O1S2;g00HWS2<Q2<fH!t/$`fD!~K%1g00IZS2=Q1p!tF'=!wf4!s%2=!#<p%!tF=>O2S2?O3!t;&E!#51$1Q2=Q1lQ1qO2S2@O3S2AQ29O5!#6f%!#:-&0!#:-&O!xJ&BO2S2C!ss$qO!wB$DQ10Q1?O1S2EQ1Bg00JWS2Fg00K7S2Gf0g00L?S2HQ2EQ2Bg00L_S2IQ2EO1S2J!#:'%M?S2KO3S2L!tK,!|p$S2MQ1CfI!}>%!#38&51q!{;$5O2S2NO2i262R'!{w$6O2i271b!s3$7Q1{Q!{^12:!uA&OQ2;Q!zX%2:!zX3O!zX,;!zX&!zS'P!zS0!su$!zS&2:!zS&;O3S2QQ!zN&O!s+$!zI,Q!zD$!z#+HQ20fI!wD$S2R!z>,f1Q!y?%I!x&,!y?$Q2?O3S2S!s=&F!xA&S2TQ2@O3!x6-2D!w;$!vr'!vi%J!vi/!vd%S2UO2O2!v^'!vY'!#?7&B!#?73BQ!#?2'!uP7!u<-Q2O!u=$SQ2T!z3'E!|W4!s++Y!{&7VO2S2W!uP0!uG&!zH$2VO1S2XO3S2YQ!u@1f=!u#&C!u9,g00M_S2Z!x\$!s;%!s1$!z5'IQ2BO2Q1If0!uV;!uS&KQ20fLQ!#3=1!ug&<fL!wg&H!w~/!s:&I!}>+!uN12Y!wx6M!wx5!u[/i283H1!s?%8i292rt!sA$9S2[!uM,H!uM$S2\!#5-&!#CI$2]!v0$N=S2^g00N^S2_g00OgS2`Q1ffJg00PnS2afIg00R3S2b!|@$HQ1AfH!s-&G!s-&FQ2IQ1AO1O3O3!s~$RPS2c!s0$SXS2dg00T\S2eO4S2fO3S2gg00UaS2hQ2Kg00VjS2ig00W\S2j!tt/kQ2jQ1UO1O4S2lQ2HQ!tu$Xeg00YnS2mg00[5S2nQ!#A<9!s%UpO1S2oO1S2!s0$qO1S2rO1S2sO1S2tO1S2uO1S2vO1S2wO1S2xO1S2yO1S2zO1S2{O1S2|O1S2}O1S2~O1S30O1S31O1S32O1S33O1S34O1S35O1S36O1S37O1S38Q1g!#=90M!{v+39O3S3:Q2mQ!uf+!s\%;O1S3<O1S3=Q1dQ1aO3S3>O2S3?!vQ+\>Q!t+&pQ2j!|K%3@O4S3AQ2IQ2_O1O3S3BO3S3CQ2Ig00]GS3DO1g00^3S3EQ!s3'SS3F!x]$g00_1S3G!s3+OS3Hg00`3S3I!s;'`^S3Jg00a=S3KQ3Kg00a]S3Lg00b=S3MQ!sQ&Q3JQ!sG$Q!sB%aS3N!#Jh$cLS3O!}m-O2S3Pg00coS3QQ!sA&UO2S3RO4g00dVS3SO7O6g00e6!t-,LO2S3Tg00eXf0f2Q22Q2Fg00fJS3!se$VQ1B!s9&jf0f2O2Q3UO3dg00gV!t4%f1O3O4S3Wi2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<!#9]&!#4#&U!|'$h5S3X!~>%f0i2=7__arith!sZ$=!#Fa&Ag00hRS3YQ2fQ2kO2Q!s1&!|%&2S3ZO3O1eQ!}r&!sC$lO4eQ2^Q2_Q2gQ3?Q3Bg00iWQ1FQ1Z!#H'%UQ1F!#Kk%U!s<0[O2!#3~'000!sH'FO2S3[g00j?S3\g00j[!sv%!#Fy$!#F:$>2HapB012>Q3[Q3\!sc'!sz/12>g00k?S3]fI!#N#%_Q1UfIO2S3^!sY']O2S3_!s4'\fK!s9$!tj2!si%^O2Q!s_,^!uL,!s\$^!s\7L!tG/LO2Q!t9/N!t97!#WX$2I!{r$Q!{z,l0!wm%lNS3`Q1Af2O2f1Q!|6&O4S3aQ!|6,llS3b!{^:mPS3c!sB7Q!|99Q!|4'n4S3d!s1&WS3e!tz$2!|?+f!|7'aO2S3gO3S3hg00o:S3iQ!sT&3O2S3jO4Q3SO7!t>@Q!t9$Q3j!s|'eO2O3Q3i!s?'!t=+dO2S3kO3S3l!t#&O7Q1uQ3KO1Q!u`V!tH339O2O3S3m!tK$l!u3Ih!tx-!u9+g!so%n!tu+O8Q3TQ3W!~A%!~5%!~+%i2?4__x!#NT$?i2@4__x!#=/$@!y:&!#Ub'1!w9&of0!z&&`f0Q!#UI&1!v@&p!#V?01!uN$S3qQ1`f2!#Um%!sB&2Q!#WW&1!u'$S3r!zf012?!s+$@f0fLfNf>O3!#3V$i2A7__sat27!s7$Ai2B!s7&8!s7$Bi2C!s7&9!s7$Ci2D!s7%30!s7$Di2E!s7&1!s7$E!u&+!#4C%38O2S3s!u6$!s<-=O2S3t!u?0Q3t!u@'Q3s!wF%2O2!#4t/3?!#4t0!#:J'g00oa!sM%!#BI$gO2Q1pQ2VQ2Vf7Q!#Cn$2!#7\$B!s2%f0O3i2F1z!wo$F!}}3!}d'!}_'!yZB!yK$2VO2S3uQ3QQ3u!z:+!yK9!tV+Q2VO3f0!#83&\!tu$VQ1Fg010lS3vQ1^g011IS3w!#?v$3xO2S3yO2S3zO2g011iQ2VQ3zg012LS3{!#Y5&U!t`&|Q1T!sH%O2S3}O2Q1SQ!s<+!#`m$!t6$Q1^O2S3~O2S40O2S41!t-$37S42Q3|Q3}Q3|Q41g013`!s7$|Q22p-0Q3|O2O3g014FS43!{\'TQ1Af0!w#$0!s4%Q1Ag014kS44Q1Tf1f0O2O1i2G1y!sM$G!sS%S45!v9%!#NZ&VO2Q3zQ40g015IS46!t1'!s%/V!t=0!s19!xr%A!s~%g015oS47!tg+6RS48Q1V!tg&4O2i2H1m!sc$H!s+$3Q1FQ1F!tf&1FO2Q3yQ3~Q!ta83v!taE!sJ$!ta+Q!t\'Q48Q3v!tW,!tR1^Q1^!tR'^O2S49Q3x!y@%76S4:g017[S4;!tY-wQ3w!tQ:4!#Rb&3wf0O1!t;&0S4<Q1pQ1^Q49O<S4=OBOBO<O6!|;Cg018:S4>!#7vURQ3i!|L/!sS@ug018^S4?g019ES4@Q!}B+1FO2S4AQ18O3S4B!#9d+!}F<!{y41EQ17O1O2S4CO2O2!}['O4O3O6O8Q26Q3E!#cR$4DQ4D!#QJ&:Q4D!u{$9hQ1ffK!#OU$Q3YQ2afJQ!#MS-I!#M[4!#MS-Q2cO3Q2dQ2eO4S4EQ38O2!#5s$1Q1pO4g01:iQ4D!#b],Ag01;Kf0O1Q3YQ4EQ3@O2O3O2i2I2bs!xI$I!#6X2AO4eg01<H!#6Z$O2O6O6S4FO6g01<iS4G!#Dz+!sJ%lQ3CO3O4S4HeQ4Hg01>1S4I!sB$!t#$KQ4EO3S4J!sX&3A!s/'?!sj,!#K3'O3O3S4Kf0O4Q!t;%KQ4EQ4KO4S4LeQ4Lg01?@S4M!#R++K!#]/&FQ1GO3O2S4NQ1IfJO1O3S4O!#]\/!sS+K!sS+PQ1IfI!sS%Q!sS9N!sS+RQ1IfH!sS%S!sS22BO2S4TQ2]O3S4UQ3\O2S4VO2S4WO2fFQ4MQ4QQ4WfE!s1$SQ4VfD!s1$UQ3\f2Q1GO4!s$%!t%,!uC$!yL&K!yL0J!yT5!yL>X!yL$!u0%Y!t,-P!t,&4XQ2nQ3!{,$Z!sO'[!sO-R!sO,3=!sG'\!sG-T!sp-k!sG%!uz$!s$%S4]eQ4]eg01?[S4^Q4XfKQ2Hg01@dS4_!zq%ADS4`O2S4ag01BMS4!uf$4`Q1FQ38O4S4cQ2HQ4aQ!s@,KQ4ZO4S4d!s@4NQ3=O4S4e!s@4OQ2kO4Q2IQ4aO1S4f!vR%O3S4gO3S4heQ4hQ4M!#<3'fKO2S4iQ1TfKQ1[O2S4j!#<1$!sH+JO2S4kQ1TfJ!sH&lO2S4m!sK&3^Q1TfI!sA&nO2S4o!y:&pO2!xu$iQ4jp-0Q!#Jn4Q!#Ja$1O2S4q!#?t+!#JP7Q!#6qY4?Q!#I`'S4rg01Bm!sX7f3O6S4sO7S4t!#I,+!#7vE!t''!#Gk<pB!#Gc$J4__p!#Gq$JS4u!v2&1!#xE&0O2S4v!v+%w!wD&1!#Fm5JS4xf0Q1TfL!w=&yfLfC!#F{&!w1:!w#\4s!u}BjQ4?Q!#:>$4AQ11!#ck$3!w:+zO7S4{!vr+4z!vHC!v@'|!v@+f1Q1Tf0!ue&}O2S4~Q1Tf1!#Sr2!v@'50!v@$!#RM%S51!v@/O4!zV$mQ4p!s/$kQ4lQ4uQ!vu$4jfKfA!sQ'Q4|Q!sr-KO2!sD/!so&oQ3\Q4MQ3^Q4n!so,lfJf?!so:JO2!sD/O4!#5|'!}3/g01CQS52Q2afL!#5|/K!#6+4!#5|<53Q37O2S54!#XE$54!$#@'!t:,Q52Q53Q3;O2S55!sO&5!sO><O2S56!sO&6!sO'!#5q&S57eQ57eg01DVQ53Q2HQ4_Q4;Q1AO2S58Q4b!s4%Q37Q1[O4Q2HQ!s=0;!s=9<!s=&IQ58O1S59!#59%5:O2S5;eS5<Q5;Q1GQ3\eQ3\eg01E`Q2afM!va0L!vi5!va<Q59O2S5=eS5>Q5=Q4Mg01FjS5?Q1ffOQ2afN!t'0M!t35!wf>@Q4bg01H3S5AQ2FQ3>Q2KO4S5BO4S5CQ1SQ!t8'!sR$Q!sM&:!sM&DO4S5E!sM;2mQ4ZQ1^Q1wO3S5F!s[&GO4S5H!t&<>Q3UO4S5IO4S5J!sM;5F!sM&!sy$L!#8H$5MO2S5NO2S5O!#8R$!#\Z%`fK!#U\$5PO2S5!#UZ&K!#R|$4CO2S5R!#4n\!#7^P!#Xc'kO3S5S!#4]&5T!#4MH!tu&!#7P&Q3pO2S5U!#4:4f0Q4yfL!#3<+S5V!uZ]{!uZJ!uT+gO3S5WQ3iQ!#JH'S5X!uZQ~Q1_Q3o!wh&Y!uZ851!uZ%S5Z!#5&+!#39&!#J@$5@!#Xm$5[!xt&\!#Xp'5[!xr,O2S5]eg01I:S5^!s\$>O2eQ2Fp-0g01J@S5_!z>'BO3g01J]S5`!z\'g01KbS5a!sI-S5bO4Q!ss%5bO2n!$,_&20101eQ5CeQ4MQ5EQ5O!zn0M!#ZL%!zh&M!#[4$4CO2!ze~!ze0n!#?EI!zT:r!#;e6!#>|$NQ1[O2fNfE!#>yd!zUKm!zG0!zDWq!wD%!uJ9Q1UfN!uJ1!zE98O2S5c!xK0Q5c!xL,O2e!yE&3:!z:+Q!z5,DO3Q!z0,Q!z',DO3S5d!z',d!z'6E!z'%HQ5N!z'0L!#X>$5eO2S5f!z1&LQ1w!#5s'g!#5s~!#5s7!#Vo$!te$hO3S5i!#3J'j!zPY!#fL$!sw$kO2S5l!z];M!z]%M!#C>+S5m!#67~!#671!up%wO2S5nO3S5o!#6B1p!z|V!us%!sz$!{-%S5r!{1>M!uv'S5s!{4>4ZO2S5t!vt&u!{7,t!yR,O2S5v!{:'5F!{:7G!{:;GO3S5w!{:,w!{:6H!{:%JQ5M!#Po%5QQ5R!#Di%_!#}D%2S5x!#yq&1L?S5y!t=%1IQ5P!#[=%Q3UO3S5zO2Q!#L5orQ4zO7S5!#KP,!sP95TQ5X!#4KD!y5$SQ4vQ4}O2S5|!uk$UQ5Y!#4M0f0fLfAO2!x/%!vD$xQ5zQ!#k[`k!}]$g!#kPB5x!#`h&g01M?S5}!xN&PQ1pQ!#?o~!#?o/5SQ!#3E$~!#8Nb1`Q3p!#{<$!#8V8Q!#?f&Q3{g01NOS60Q1hQ1i!yv%!|'%!$$+&^O2S61Q43!#J|%60Q3wQ1_g01NiS62!s`,!sX&!#hf%!$&~'63!#gm,!xBbPQ3iQ5h!xBC61!#f++Q!$J/-L!#B5$64!$J20Q64Q3x!#NU$f=f1g01OKS65!s_,M!s_&6!$=i$f!uO$7O2S68Q1TQ67!sl$6!sl$S69O2S6:!~8%!sG2!$#d$O2S6;Q42Q68Q6:!sJ4!#km,^O1S6<O2S6=O2Q44Q68O!wT$!#lI%!#ps245Q67Q67!wM&!tr%>Q69Q6=!#nd81`Q!#pGD`!sS&!#nd41`!#nd8S6?Q66Q66!tX'6O2Q3xQ6<Q4=!#m_$f0O4Q6!#nd&!y04a!#^-v5S!~u$f!#:C&6@!z1BfQ4?Q5~!#mY+!#5rA!swJW!sw+!~AH!$#1'!zO'0!zO&A!$PR$Tf1!yS$A!yw+!sQ&3p!$Q>$Tf2Q3oO!#~[9!{<&3O2S6BfO!$18$212=i2K3Hx!|[%KO2i2L2Hx!t`$L!y1%O8!#Z1&5]!s+$!#:\%Q!#:W-\O1g01P2S6Cg01PRS6DQ1a!$@b%!#:n%!#E$%!#<L+3>O4!#<q4I!#<q:IO3S6E!#<q'6E!#<q5J!#<q$L!#\|%1SQ5fQ5g!#<q+^!#?a$6F!u;6eO1Q1l!#<l&6G!#<lZ!#<MEjQ5p!#<MH!#<B%lQ5r!#<B3MfC!#<B-6FQ6G!#6~`5hQ3iQ5n!#6~CF!#6~&Q!#<='eQ1lQ!#Eu~!#Eu/5iQ!$=~+4O1S6HO2S6!y;$J!#<Pe5kQ6H!#<P=!#Ec%Q3{Q!#<K-l!#<K0!tc%K!#<K4Q!#<F563Q1lQ6H!#6N&!sb$L!#<Ah6I!xADK!#<A9M!#>a%M!#<A2M!uA$lO1S6N!#<I%<f1Q!#<D-N!sb&O!#:F%P!#;M,OQ6NO2S6QO2S6!#GL%!sG3H!#<:&SQ42Q6PQ6R!sJ3!#:c,6HO1S6TO2S6U!#<:%P!#<:H6>Q6QQ6U!#</_6?!u&$O!x-'OO2Q6NQ6TQ4:Q!$'2K<!xs&6LO<!#<4-SQ!#<4~!#<43i!#<41V!#;;F6J!#<4L!swH5o!#<4d!z?$W!#<40W!yq+!sQ&5k!#<4+5q!#<4;6BfP!#<&+!s+$K!#AL%!#;u4v!{8$!#9`6uO1Q6CQ6DQ1w!#=f$!#;k;5F!#;k6K!#;k:KO3S6X!#;k+X!#;k5Le!$#v,O4g01Po!sq+!#nb$!st$O2S6YQ5BQ2HQ6YQ5D!s/'G!s/'I!s/'KQ2IQ6Y!#lJ&O3O3S6ZO4S6[eS6\Q6[g01R9S6]p,2fxQ1fg01SFS6^Q2zQ2HQ2FQ2!sk$2FO1O3S6_Q2HQ1:Q4`O1g01TTQ3@O1S6`!s>-Q6`Q2I!s4'!tK%S6aQ4gQ5:Q6ZfO!#n9%N!#nQ4!z7%!ty'bQ2c!#nJ$Q1~Q21fPQ29g01UZQ2jQ2:O1S6!$$-$`Q2n!#7]$!s4,!#7n$!s9+38!sB-k!sP0l!s40m!s40n!s40o!s40p!s4/2!sB,3@!s=-q!sK0r!s40s!s40t!s40u!s40v!s40w!s40x!s4+4Z!s=-z!sK0{!s40|!s40}!s40~!s4/30!s40!vm-=!s=-3!sK04!s405!s406O1Q2I!y0%3!s$aS6d!$-N$VdS6eg01WkS6f!#sX&lQ3@!#wJ$6eQ6fQ!$YN%!$Y0$>!~8$2IQ6e!z^'gQ1hQ3<!t{%!#xS2E!$l39!s%~!s%^7!$e`4!s$~!s$$S6hO1S6i!#{s7!s=8<!s=81i!w3&6h!s}%j!sJ6!#C#%!sB8j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=82!sT92!sT:q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=830!s=9!yU932!s=93!s=94!s=95!s=96!s=%!$+E&!s$c!t-$AQ3>!s/':!s/&5F!sA35FQ2IQ5!#<H%S6k!sh,!#?<$5AO2S6lQ!$%t$!ss%3>O!#5y$lO1O3Q6k!sU&!s%&`Q1!s[$mQ4;O2S6nQ4`O2S6oQ4bQ!s4$!s/$mQ4;!uz$`!uz$8Q1gO4!#jl%@!t/&o!tf$9S6pQ4KQ22Q4_g01Y2S6qQ3E!$EA$2S6r!sw$!s9+Q!sU$O4S6sO2Q1BQ6rg01Z<S6tQ1fQ!#@R$3UQ6_Q6ag01[>S6uQ1~!#?n$g01\KQ1AQ6bO2S6vQ6ZO5Q!$FW&8Q6sO3dQ3!$R%$9Q2!tP$wf4f3!%'}%L!$sd-g01\kS6xQ2afP!$0=/!#@z5!#@r-!$0=06yg01^1Q6pO1S6zf0O3S6{Q1SQ2E!#F-%!$},$1_6S6|g01`?S6}Q4gg01aHS6~O2Q6zO2O2Q2KO3S7!%-t$!$t<&R!%/9%7!%16'M1rpB112M!u;%bLS72Q1ffQQ6yQ6pO4!$v61PQ21fQQ!%&M43YQ!u4$cQ!u4%73!%%O$1dTS74Q6yfQg01e\!sD&5!$v9'O2S76O2O2i2N1RpB012NO2!$wa/!vv%Q!vv0P!v~5!vv=77Q!vl&78!vl&!v82S!v8'9!#K#,MQ1SQ!v-%RQ77!v-7QQ21fR!v-977Q!u|%Q74Q77fRQ!um2:O!$xY&N!$zI=RQ20fS!$zI;!%#2&O!$zI5P!#L4%!$zIGT!$zI@S7;f0!wW0S!wW0R!s-&Q!wg,!wW><!wW+=!wW9U!wW'>!wW9TQ7<!wW7SQ21fT!wW:<!wW/<fT!wW3?!#Q1&!uW%T!uW0S!u_5!uW>@Q6zf1O3S7A!uW31C!%9R$Q1CfV!u]'B!u]9UQ7@!u]7TQ21fU!u]11!u]'@!u]/@fU!u]3C!|n2!t%1VQ20fW!z-<W!yr&S!z-6T!z-OX!z-CDf0!wO&V!wO0U!s-&T!w_,!wO<Q6zf3O3S7E!wL66!wL'Y!wL'F!wL9XQ2afW!tS0V!t[5!x|>G!x27WQ21fX!w/14!x2'G!x2/GfX!x23H!zg%!uH27!uH'Z!uH'I!uH9YQ2afX!uH0W!uP5!uH>J!uH7XQ21fY!uH15!uH'J!uH/JfY!uH3K!zR>ZQ20f[!zR<[!z>&W!zR6X!zRO\f1O2S7L!zU?Mf0!w=39!w=$7LO3S7N!w79\Q2af[!w70Z!s-&Y!s-&X!w7@O!w77[Q21f\!v618!w7'O!w7/Of\!w71!ti,]Q2af\!ti0[!tq5!ti>P!ti7\Q21f]!ti19!ti'P!ti/Pf]!ti/!xu>^Q20f_!xu<_!xa&[!xu6\!xuO`!#4I@f0!vX&_Q2af^!vX0]!s-&\!vh,!#4K=!vU5_Q21f`!uY1<Q!$b0'_!t;0^!tC5!wm>Q!w;/Qf`!w;1!tT0`Q21fa!sB$S7!%=i+=Q2;!w2&a!vv&]!w26^!w26S7S!#jk'!t:%!s~0!uW+`!uW0_!u_5!uW>TQ6c!uW+TfaQ6g!uW;aQ21fb!w,1>!uT,b!u@,!uT4_!uT6!y@%ef0O1Q7SQ23Q24Q2Z!#JX$!s+$!tL0cf0fd!tK1@!tK,d!t7&`!tK6a!tK80127f1Q20f0O6!t:2bQ20fc!t;1?!t;,c!uL,!t;4`!|B72PQ2Q!uR';!uR5eQ20ff!yQ&U!s=+Bf0!t@&f!t+&b!t@6c!t@/S7V!uX4O!uX6dQ20fe!uX1A!~t,e!vY,!t>4b!uX6g01f`!#40:fQ20fg!t:1!#40,g!u>,!t:4d!#40Nh!#40>fBQ4M!|T'!w%-Q2OQ!vR+Q1!$oS,B!%FW$2XO3S7W!t>01CfD!#>t&g!tD5S7XO2f0Q4MQ7WQ7Xg01g:!s|+1PQ2EeS7YO2S7Z!}|,e!}|0d!s-&c!s-&b!}|>g01gXQ6dQ7YO2!vM%Xf>Q7YO1!#T9&XO2S7[O6!u7&7Z!uN$!zQ'X!tk$BQ19f0!s?$!yS%Q7[Q1CfC!v#$f0O6i2O1ApB212Of:!#q%$i2P3Hm!$#%$P!s+$4!s2/i2Q4__rc!s4$Q!s}$Pi2R4Hinv!s4$R!$6P$n211100001012!#rC%!sF$4S7\i2S3Hfr!s6$S!sVCi2T2H!#Rr$T!sRC!y1&!sL&0!sL-!%\A$i2U1e!u1$Ui2V4Hsok!s4$Vi2W3Hfb!s3$Wi2X3Hv!s3%Xi2Y5Hpin!v0%Yi2Z4Hsc!$#u$Zi2[3Hs!v'%[!tK$8fDf0f@O7!t_%!%]'$!%NA&!%PB+!%N<$!s6%Q!%Km'!%Kc%!sM&1S7]O3!%2S+2hQ2KQ2iQ!%J9%=!s%~!s%uYO1!s$~!s$<S7^O1S7_!%MV,7`Q3CQ!$-7CH!$$$T!$1l$7^O2Q3QQ3R!#~_&6!$-X;!y1$Q7^!%ks$!%G&+!sE$!%Fw+Q!%94$7_O2Q!%Fb57`O4eQ4FO6Q!%$|3!ud$O3O4S7aeQ7aQ!%$w$!%$j=7`Q!%$j07b!%$j27bO4S7ceQ7cQ4MQ!%$>$!%#o$!%#H-4TQ7]O3S7d!$g`$7eO2S7f!%#>,7f!%#>'7e!%#>$!sS$!%#>3!$~=$!$}r$!$}W;j!|J/gO!$}d37heQ7heQ!$}_+Q4aQ!$}4+!$|{'!$|j67gO4Q!$|b,7iO3S7jeQ7jQ!$nR$!$mS$6\Q6[Q!$#4+!#e[%6_Q6aQ7i!#~='!#}o8Q6pQ7bQ22Q!#fi6!w>%k!#fi&Q!#fd6Q!#f_$!t8&!#fR37k!#fR%!#fG<Q!#eE5Q6|Q6}Q7iQ!#e64lQ7!%n/-MQ!#cR$pB!#cM5!#bZ+lQ!#bF1!#aA/!#_O,!#^\+lQ!#^H1!#]C+!#\P+lQ!#\617CO2Q7Df0Q!#XO+lQ!#X51!#VJ-lQ!#V017KQ!#RP'lQ!#R<17\!#:fH!#:`h!#:[$!#:S$!#:L$!#:E$!#:<$!#:4$!#:,@!%pv'102!t,$!s'$!#Q#=GQ20fH!#Cu6!%jR'2N!#P#+eQ2;f0O6!tT$4Q21!s3/!t3<EQ1Ig01h]O1fF!t:3!sA$j0O!%g8&F!#D|%B!#E85C!#E8'!%g20!#Co'0Q!%~{%!%l1%!{N2!%ko$1PQ!%kb$!{I$!#El/G!#Rv@ei2\2WM!s5$\i2]2WZ!s2$]i2^4Cbad!s4$^i2_2D!s[%_i2`2D!%+g$`i2a3HZ!%V5$ai2b2H!se%bi2c3HS!s?%ci2d2HS!s2$di2e4HFR!s@%ei2f3HF!#Ae$fi2g3H!%d<%g!x~%i2h2H9!s2$hi2i3H26!s3$ii2j2H!t_%j!s+$9i2k2ZP!s2$ki2l1!t>%li2m2!t/&!%DL$Ni2n1!ug%no").
Qed.
End FXG.
