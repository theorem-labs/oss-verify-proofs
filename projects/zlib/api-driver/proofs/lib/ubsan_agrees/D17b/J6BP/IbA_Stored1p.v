(* ZIB_P, arm group Stored + Type + Done (g-residue): the STORED arm's walks on the plain image up to the copy loop
   (            arm +0x1ec; NEEDBITS(32) loop head +0x234, pull +0x20c .. +0x230, in() return +0x248; bits >= 32 path
   +0x330; the length check +0x338; the length store +0x34c; the copy loop head +0x3ac; the end +0x4f4 / +0xb48), the
   P twins of J6B/IbA_Stored's first half (       ).  On P the loop's exit test follows the byte (`bgeu s0,s8` with
   s0 = the bits before it and s8 = 24), a0 carries bits to the head, and s9 caches in_desc.  The check and the length
   read 88(sp) = 65535; the copy loop reuses s2 / s5 for out / out_desc (hold and bits are 0 there). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbCb6p IbPull6p.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_IbA_Stored1p () := KReplay.lz_vm "#$,nI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!tAG1I!uQ=Z00!t_25Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8PropExec4getrK!w>D1!w>>Z!vq/!tk-4True01C!t'@4BvWfC9!u8U2E1:SymEx2Expr2zw!v?83and00C56Stdlib6ZArith6BinInt1Z2lt!uO@1!s`<3pow!s}>e!s_=sub!x:9or!tx>3add!vEZ6MemRel4cellC:!siU4D17b2DP5DPImg5psegsK!|,;3nat!x~4!sE2!y%B;bv_unsignedC!xC8notK!}VC2!|]>N00!tQA5bv_eqK!}%;1!te86eq_ind!}_:x00I!}_V6CatSim6msteps!~Kcmkst!xq\3D6P6Segs6p7s6p_rom!t\W7CatExec6wbytes!#6E:?!s<26BvBase=Z_to_le_!sc%!|=<mul!#7i;4bool00!|]Z9!#3|$Tac6reg_in!zI<4lis!{s?!sF%1K!tvA!sf-5Lists7ListDef6Forall02I!~vZ!u?%8sidecond!v0\!so+c_denot!vwd3mkEC!#3I;app!x%eNoVals!snd2F!y]e3F0'K!x1j!ycC1K!#@D?5Instr;branch_!sx$2K!#=3c4expr!som1!vKk5!sok3!soa6region!wcV6I4!#5W%9micromega:ZM!s1';!#5l$!t_$!#Dp3!#4620K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eK!#<Q4!u@-uni!t\?4ki!|3%!t|D5!sJF4K!uHL!tA77EnvRing5PE!{=%!stC3Op2!tg8!sp2!#9h=!v>$!uvG3!sJF7!u$I1!x<<8B!sq&!sH6!{,-CZ!sT$Checker_sound!sXA=!sX0!sR6!zy&4f!#C7:5False!#;Y[!#Ka-e!#I/a<cell_read_at!#EP78!#EP$_r!#AF;6modulo!sF=of_nat!sF<9mod_small!vk6;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!v>9!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#4y;3na!#4x8!|p63!~rE4!sIE7!#Jz_3rdn!#NSC1!#IdRbytes_le_to_Z!z\<7add_0_r!xk,7!w'&?Relation!z],flexivity!sTEBPreOrder_R!s]&!#U-<;le_preorder!#I$B1!#H7`9scs!#H8i=!t`%_o!}g$!#RO73and!#]3-!sA-!#[$$!#G$d7pins_ok!#=n<prod00I!#Dpi0K!t7A1!#8Devv!v5d8vb_go!#Kmf8f!spk7rg!sp$I!#Fpg0!#4DD3!|:a7flat_ok!#P]<snd!t1a6sok!t0@fst!#5NJ>Riscv!sE+8store_ok!#Hj?1!xDd>symex_!t<'!~K3Peano2le!#b~44Znat5Nat2Z6inj_le!#;<A7!#>^%!uG@3!#@6<to_na!#5Nd8!{,&!{we;!vY&oundC;!ssU4D17b4J6BP<IbA_Stored1p3FXG5isH_C!tpd4RVal!#QX`9sym_state!#T+[!#7'33!sok9!sok<!#lz?3!#5Iasentry00K!smh1I!x?k!#a+a3run!|Se!uK$!t_%!#6F;6length!#8^aregs_ok!#8Ab_reg!#<<echang!#P/[!so-sr_pins!uMa5sr_i!#;Tbinv!v~d4s_pc!sia9mem!#GK_!v2+_log!#ri9x!#ri98eq_tra!wVc6sr_getC3!#tZ$7tactics<f_equal_help!#AxD5C!#5vc6szwrap!uD^Aux>!sk%32!#VG%!#;sqsto_H!s{wE".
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
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].

(* the code points: the NEEDBITS(32) loop head, in()'s return, the check, the length store, the copy loop head *)
Definition sto_H : Z := (addr! (AddrP.f_inflateBack + 0x224)).
Definition sto_R : Z := (addr! (AddrP.f_inflateBack + 0x238)).
Definition sto_E : Z := (addr! (AddrP.f_inflateBack + 0x328)).
Definition sto_L : Z := (addr! (AddrP.f_inflateBack + 0x33c)).
Definition sto_C : Z := (addr! (AddrP.f_inflateBack + 0x394)).
Definition isH_C : cfg := CFG [] [] [] [sto_H; sto_E] [].
Definition isL_C : cfg := CFG [] [] [] [sto_L] [].
Definition isC_C : cfg := CFG [] [] [] [sto_C] [].
Definition isD_C : cfg := CFG [] [] [] [pcb_disp] [].
Definition isI_C : cfg := CFG [] [] [ELit AddrP.f_ib_in] [AddrP.f_ib_in] [].
Definition isF_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0xe94))] [].

Lemma land24 : forall x, 0 <= x < 32 -> Z.land x 24 = x - Z.land x 7.
Proof.
  intros x Hx. rewrite <- (Z2Nat.id x) by lia. assert (Hn : (Z.to_nat x < 32)%nat) by lia.
  revert Hn. generalize (Z.to_nat x). intros n Hn.
  do 32 (destruct n as [|n]; [reflexivity|]). lia.
Qed.

(** BYTEBITS, bits <= 31: to the loop head (a0 = s6 = the rounded bits) *)
(* zlib 1.4 (                 , STATEMENT EDITS in this text, read off inflateBack + 0x1dc .. + 0x240, + 0x324 ..
   + 0x350, + 0x3e8, + 0x4e0): the arm does not load in()'s descriptor into s9 (it is read from 120(sp) at the call:
   the FR / CP / frame-cell parts of sto_bb_small / sto_bb_big are gone and sto_call takes the cell); the loop's
   exit test is `li a1,24; bgeu s0,a1` (1.3.1 compared with s8 = 24: the `x24 = 24` premises are gone, x24 is
   state->lens at 1.4); the copy loop keeps out()'s descriptor in s2 (from 80(sp)) and out itself stays in s1
   (1.3.1: out in s2 from the frame, the descriptor in s5). *)
Lemma sto_bb_small : forall (M : word -> option byte) (R : bvmap 5 word) (hold bits : Z),
  getr R 18 = zw hold -> getr R 22 = zw bits ->
  0 <= hold < 2 ^ 64 -> 0 <= bits < 32 ->
  exists R', msteps DPImg.psegs (mkst R (zw (pcb_arm STORED)) M s6p_rom) (mkst R' (zw sto_H) M s6p_rom)
    /\ getr R' 18 = zw (Z.shiftr hold (Z.land bits 7)) /\ getr R' 22 = zw (bits - Z.land bits 7)
    /\ getr R' 10 = zw (bits - Z.land bits 7)
    /\ (forall q, reg_in q [10; 18; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R hold bits H18 H21 Hh Hb.
  unfold pcb_arm, sto_H. cbn [Z.eqb Pos.eqb STORED TYPE]. symex_pc_lit.
  symex DPImg.psegs isH_C 10%nat [false] (@nil (option expr)) [(18, EVar 33%nat); (22, EVar 34%nat)]
    [(33%nat, 2^64); (34%nat, 32)] NoRegions [0; hold; bits] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x1dc))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-BBS" G end.
  assert (L7 : Z.land bits 7 = bits mod 2 ^ 3) by (change 7 with (Z.ones 3); apply Z.land_ones; lia).
  assert (L24 : Z.land bits 24 = bits - Z.land bits 7) by (apply land24; lia).
  pose proof (Z.mod_pos_bound bits (2 ^ 3) ltac:(lia)) as Bm.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A, zalu_srl_small by lia;
          f_equal; rewrite L7, Z.shiftr_div_pow2 by lia; reflexivity|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A, L24; reflexivity|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A, L24; reflexivity| fr_done Hfr].
Qed.

(** bits >= 32 at the arm: BYTEBITS (s6 &= -8), then the check *)
Lemma sto_bb_big : forall (M : word -> option byte) (R : bvmap 5 word) (hold bits : Z),
  getr R 18 = zw hold -> getr R 22 = zw bits ->
  0 <= hold < 2 ^ 64 -> 32 <= bits < 64 ->
  exists R', msteps DPImg.psegs (mkst R (zw (pcb_arm STORED)) M s6p_rom) (mkst R' (zw sto_E) M s6p_rom)
    /\ getr R' 18 = zw (Z.shiftr hold (Z.land bits 7)) /\ getr R' 22 = zw (bits - Z.land bits 7)
    /\ (forall q, reg_in q [10; 18; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R hold bits H18 H21 Hh Hb.
  unfold pcb_arm, sto_E. cbn [Z.eqb Pos.eqb STORED TYPE]. symex_pc_lit.
  symex DPImg.psegs isH_C 10%nat [true] (@nil (option expr)) [(18, EVar 33%nat); (22, EVar 34%nat)]
    [(33%nat, 2^64); (34%nat, 64)] NoRegions [0; hold; bits] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x1dc))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-BBB" G end.
  assert (L7 : Z.land bits 7 = bits mod 2 ^ 3) by (change 7 with (Z.ones 3); apply Z.land_ones; lia).
  pose proof (Z.mod_pos_bound bits (2 ^ 3) ltac:(lia)) as Bm.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A, zalu_srl_small by lia;
          f_equal; rewrite L7, Z.shiftr_div_pow2 by lia; reflexivity|].
  split.
  { symex_reg HR (22%bv : reg) as A. rewrite A. f_equal. rewrite L7.
    change (-8) with (Z.lnot (Z.ones 3)). rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia.
    rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia. pose proof (Z.div_mod bits (2 ^ 3) ltac:(lia)). lia. }
  fr_done Hfr.
Qed.

(** the loop: one byte from next, back to the head (bits <= 16) *)
Lemma sto_step_h : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold bits have nx byte : Z),
  getr R 2 = zw FR -> getr R 18 = zw hold -> getr R 22 = zw bits -> getr R 10 = zw bits -> getr R 21 = zw have ->
  0 < FR < 2 ^ 63 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 16 -> 0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (nx + 1 <= FR + 128 \/ FR + 136 <= nx) ->
  cell DPImg.psegs M (FR + 128) 8 nx -> cell DPImg.psegs M nx 1 byte ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw sto_H) M s6p_rom)
                (mkst R' (zw sto_H) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1))) s6p_rom)
    /\ getr R' 18 = zw (hold + byte * 2 ^ bits) /\ getr R' 22 = zw (bits + 8) /\ getr R' 10 = zw (bits + 8)
    /\ getr R' 21 = zw (have - 1)
    /\ (forall q, reg_in q [8; 10; 11; 18; 21; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR hold bits have nx byte H2 H18 H21 H10 H20 HFR Hh Hb Hhv Hnx Hby HnF Cnx Cby WN.
  unfold sto_H. symex_pc_lit.
  assert (P16 : 2 ^ bits <= 2 ^ 16) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Hh2 : hold < 2 ^ 16) by lia.
  symex DPImg.psegs isH_C 20%nat [true; false] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
    [(2, EVar 32%nat); (18, EVar 34%nat); (22, EVar 35%nat); (10, EVar 35%nat); (21, EVar 36%nat)]
    [(32%nat, 2^63); (34%nat, 2^16); (35%nat, 17); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 256)]
    NoRegions [FR; 0; hold; bits; have; nx; byte] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x224))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-STH" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A, zalu_sll_small by nia; f_equal; lia|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; reflexivity|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia| fr_done Hfr].
Qed.

(** the loop's last byte (bits = 24): to the check *)
Lemma sto_step_e : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold have nx byte : Z),
  getr R 2 = zw FR -> getr R 18 = zw hold -> getr R 22 = zw 24 -> getr R 10 = zw 24 -> getr R 21 = zw have ->
  0 < FR < 2 ^ 63 ->
  0 <= hold < 2 ^ 24 -> 0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (nx + 1 <= FR + 128 \/ FR + 136 <= nx) ->
  cell DPImg.psegs M (FR + 128) 8 nx -> cell DPImg.psegs M nx 1 byte ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw sto_H) M s6p_rom)
                (mkst R' (zw sto_E) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1))) s6p_rom)
    /\ getr R' 18 = zw (hold + byte * 2 ^ 24) /\ getr R' 22 = zw 32 /\ getr R' 21 = zw (have - 1)
    /\ (forall q, reg_in q [8; 10; 11; 18; 21; 22]%bv = false -> getr R' q = getr R q).
Proof.
  ltac2:(KReplay.run1z (kr_t_IbA_Stored1p ()) [] "#&2wp%1p%2p%3p%4p%5p%6p%7p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15!s2%6O1S17O1S18O1S19g002;S1:Q10Q11Q15O1S1;O1S1<O1S1=pB1000g002]Q!t=$3IS1>!t4$!t+&?O1S1@Q19O2S1Ag003nS1BQ!s%-g004LS1CQ!t=$4fS1Df5g005hS1EQ1@g006KS1F!s|/Gg006iS1Hg007ES1IQ1@Q1GO2dO3O2g007hS1Jf4O1O3Q!t%$Q1Df6Q!sw$Q!sr&>Q14!su%KO1S1LQ1HQ!sp&L!sp$S1MO2Q!sn57!sn4!u\$N!ss%O!sn-O!sn&P!sn$!sW'2!s]'!uD$!s\%QO1S1RO1S1S!t9/8!t91!t6$TO1S1U!t4-U!t4&VO2Q!se19!se->Q1T!t:%W!sb-W!sb&X!u`%6O1O3g008mS1Yg009HS1Zg009dS1[f!x3$\Q1Zf9g00:BS1]Q1G!t+'!s%/!uP-^O1S1_O1O2S1`O2O2Q!t$$:_S1aQ!s{'b!s{$Q!sv&RO2S1c!sR&Q!t@&Q!t;,^!st%d!sH+a!s=$3O1f9O2!tn';;S1eQ1`!sB'O2S1f!sY+!t@'!wY+!{]$gO1S1hO1S1iO2!y`$;XS1jQ1ag00<2S1kf;!sv,Q1kf>!s5$!s^$l!t'%a!s=,!x[/5!v1'O1S1mO2f;!t0&<OS1ng00=RS1ofAQ1kf?Q1l!sB$>ZS1pQ!s%7g00?9S1q!sv%rO1S1sO1S1tO1S1uO1S1vO1S1wO1S1xf<O5Q1nQ1ofBf=!sg$qO1!s<%9!v`'kfB!tE'?XS1yQ18f0O2S1z!vr$Q1z!sJ&mO2!u1&@BS1{!z,$=fEf1O1g00@[S1|Q1<O1O3O1!#3$$i201xpB1120g00A=S1}Q10f0O1Q10f1O1!tR$CQ10f2O1f1f0!{+&BQ1yf3f!vv$yf3f1O2O3S1~!s}%!sI,2f!wU$yf2f0O2!sc&0f3O1!sA$3!sV%S20Q1~!sB&4O1!t$$3!#4s'A[f2!tJ%f0n20010!s#$12!s-%0i212b2pB0121i222b1!s2$2i231n!s1$3S21Q!uR420!uq$1!s+$2!s+$3S22f0Q1!~>%8!yC-!|Q+2!s%7>Q1K!y\+2!|t+!s$/S24Q1HO3S25Q1JQ24O1S26g00B?S27Q1BQ24O2!vY+Q18Q25!v[$!s1$6O2O3dO4i241HpB2124S28!#3Y&!t{$!t/$Q1I!s2%O2dO3Q26O3S29g00BYS2:Q19Q25!#7y$C5S2;Q1A!s%$Yg00COS2<Q1og00DSS2=p,2fxfFf1fGg00EUS2>O5Q!s>'0!#683!v%+!s/'!v#;?O1S2@g00FaS2AfG!sp$kfE!{M$S2B!zn$GdS2CQ1x!{C&!#32'2D!y_$2>O5O3!z^'9Q1Df0!#6T&L!w/&EO2S2F!t+&Dg00HaS2GfAQ!#4s$!#94$!sg7O!sg&H!#8n+6O1S2IO1S2JO3S2K!s_9W!s_&LO2S2M!sb$efC!u4,!tA%0Q1@O1S2NQ1Cg00I>S2Og00I^S2Pf0g00JfS2QQ2N!#8u,5O1S2R!t,$Q!sB0U!tA&SQ!sY3NO1S2T!sY/2E!s/'L!s/'Hg00KFS2UQ2!sV$VO3!s$-2g00KfS2WO3S2X!ug,!~6$S2YQ1DfH!~\%!#3X&51q!|Y$5!#4<$O2i262R'!}>$6O2i271b!s3$7Q21Q!|}12?!uC&ZQ2@Q!{|&?!{|3Z!{|,@!{|&!{w'[!{w1?!{w-?!{w&@O3S2\Q!{r&Z!s+$!{m,Q!{h$!{K+GQ25fHQ!{_1f1Q2AfH!yn&F!zt$O1Q!zl+!x^/!zi7!zQ+EQ2GfB!zL2!yq/!yY+D!yY22NQ!wU+!wL%I!wL/!wG1!wA'!w<%g00LFS2]g00LgS2^g00N0S2_Q1ofFg00O7S2`fEg00P<S2a!wI$QQ1BfD!s-%Q1[!s7&C!s73!sP'A!s-&@Q2UQ1BO1!yj03g00PYS2b!s0$QaS2cg00ReS2dO4S2eO3S2fg00SjS2gg00U3S2hg00USg00VES2iQ!#<j9!s%axO1S2jO1S2kO1S2lO1S2mO1S2nO1S2oO1S2pO1S2qO1S2rO1S2sO1S2tO1S2uO1S2vO1S2wO1S2!sq$yO1S2zO1S2{O1S2|O1S2}O1S2~O1S30O1S31O1S32O!s,$!#Gi$34O1S35g00WNS36Q1[O1O4S37!}f$^g00XWS38Q2iQ32O1S39Q1lQ1xQ!v4%!se%:O1S3;O4S3<!s]+Y`g00ZiS3=Q3;Q1[!yg+3S3>Q3=Q!sp&mO3S3?O2S3@!sb%Q38!sX'!#@,$!t9'!t4$AO1S3BO4S3C!sU&2gQ!wu$\0Q36Q1RO1S3DQ3DO4S3EQ2UQ2^!tD%FO3S3GO3S3HO3S3Ip-0!z'$Ug00\bS3JO1g00]NS3KQ!s3'nS3LQ1Bf1O2S3Mg00^LS3N!yz$g00^jS3Og00_NS3P!s;'`9S3Qg00`XS3RQ3Rg00a8S3Sg00aXS3TQ!sQ&Q3QQ!sG$Q!sB$b<S3U!sB;`S3V!#M9$cKS3W!{k%O2S3Xg00cnS3Yg00dUS3Z!sA$3O2S3[O4g00e8S3\O7S3]g00eX!t/7f3O6S3^O7S3_Q1|Q3R!u>$f<!sS7Q!ts9Q!tn$Q3[g00f`S3`Q3XO4Q3\O7O6O8g00gG!s^,SO2S3ag00gif0f2Q27Q2OQ2hO2S3bQ1CQ2Og00h[f0f2O2Q2hO3dg00iG!uo%f1O3O4S3ci284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x!#C4$;i2<4__p!s4%<!x{&1YQ1ZQ1[f0O2S3d!xf%e!#8]$f1Q1[O3g00if!#5M'!#5S&;!s+$<f0Q1ZfCQ1dO2fCf9O3i2=7__arith!tT$=Q!#GP%Bg00jCS3fQ2eQ35O2Q!s1&!};&2O3O1eQ!#6#%!s@$7O4eQ2]!{\$fQ3<Q3Hg00kHS3g!sK%1kfDQ1lO2Q1xfAfAf4g00lSS3h!#5}$1B!uA&Bf0O3i2>1z!uu$>!{o%!{]$Q!{e&Q3MQ!{Q&!xcCQ3`Q3[!x^&Q3aQ3c!wY%!wM%!wD%!w<%S3i!tT,0f0O3!v]%S3jf0fBO1!vC%g00m1S3kfA!#OU%2GQ2Rg00mQS3l!#6:$3mO2S3nO2S3oO2g00n1S3pfAQ3og00nTS3q!#LA&[fAO2S3rQ1Z!sF$O2S3s!#Og$!s;'!t5-Q2RO2S3tO2S3uO2S3v!t,$o?S3wQ3rQ3s!s+$vg00ohS3x!s4$rQ27p-0Q3rO2O3g010NS3yQ!#X+%Z!ue$!uy$0!s4%!xo$113S3zQ1Zf1f0O2O1i2?1y!sM$?!sS%S3{fAfA!#@&$fAO2Q3oQ3ug011QS3|!t-'!s%/]!t:0!s19]!sS&!s}$g0127S3}!td+2ZS3~Q1]!td&4O2i2@1m!sc$@!#LO%40Q1G!vQ$7!s^$GO2S41Q3nQ3tQ!tg82G!tgE!sJ$!tg+Q!tb'Q3~Q2G!t],!tX12!wz%!#CF&RO2S43Q3m!yH$13>S44g013cS45!t\,3lQ3l!tT:45!tN'lf0O1!t>&0S46Q1xQ2RQ43O<S47OBOBO<O6Q!|LBO!|L9T!#6_U!#8J$!#Kc'48g014BS49!}7,S4:!}gEYg014iS4;!x`%5LS4<!t/-!x<$=Q11Q1_O1O3S4>Q48O3!t1+?O7!#8z&!u?YXQ!u&1@!u&FQ!tr%4=Q18O3S4A!#9Y&7O8!#3}@!uK$!#[g/0O2S4BQ1Zf0Q1fO2S4C!#\3+[f!v{$D!}P$!#\_,7!w;%E!#Fd$!#8K+f0fBf8O2!#4k$O4O3O6O8Q2;Q3KQ1<O1S4FQ4F!#H7&:Q4FO1S4Gg015oS4HQ1o!#QL&Q3fQ2`fFQ!#G1-E!#Fx2!#GB:!#G9-!#G16Q2bO3Q2cQ2dO4S4IQ39O2!#Jo&1xO4g0170Q4F!v>%J!#Yu&g017RS4Kf0O1Q3fQ4IQ3;O2S4LO3O2i2A2bs!w0$AO2!#:R0<!#:R0@Q3GQ!#:,-jQ1aQ2DQ2B!#^r'EQ1mO!#Z_$!}0%>f5Q1kfA!#A'$4Mg018OS4NfAO1O6!sj&!vY&e!tg&O!#`,/!sA'9O2S4PQ!#`1-Q4P!t>$!s1$O!t1$O2!u<3@!u<1CQ3F!u</2;Q!xO/4GQ!xB%HQ1J!#]m$!#FI$O4Q!vr,Q!vm%fBO3!u^&A!uf'Q!#=g%fA!s`'f@f@f3!tB&@!vX$C!tM$!#<1$!s[%iQ3jf0fA!#<4&Q3kf@!#:x/3l!tY+1S4QO2S4RO2S4SO2Q3pf@Q4SQ!#;}-@O2S4TQ1Z!sA$O2S4U!|4%!s;'!t'/!#4E,VO2S4WO2S4XO2Q3wQ4TQ4U!s+$XQ3x!s/$T!#;x%4TO2O3Q!#;s<3{f@f!#TM%f@O2Q4SQ4WQ!#;D^!#:\'41Q4RQ4V!#:Q_!#9x'43Q4Q!u~'Q44Q!#9hK6!#L\'!sd'!#<F%!vr,YO<!#9gw!#6yH!#8g%iO2!#7Y'Z!#8RD!#7}R;!#9Y'!#7zO!#H~$4[!#7u%iO2S4\!zg&!#7k/2R!#WI&!#7c/Af7!#7c34MQ!#3h'!~>;!#7Z&4L!#3>$!~G@!#66&BO2!~P/!#3o0C!#3o0!#Qw'g019!#Kh$ag019^!s1+:SO3Q1RO4Q1a!#5<&DO2S4]Q4]!t+3EO4eg01;8!t-%O2O6!s$'g01;YS4^!sS+!#T;%7Q3IO3O4S4_eQ4_g01<a!sd$!s}$GQ4I!#`|%^!t|$!s/%!#TJ&!#U&+<!sv,!#TA'!s$'S4`f0O4Q!tK%GQ4IQ4`O4S4aeQ4ag01>0S4b!#_P&DfG!#bR&GQ1HO3O2S4cQ1JfF!#e73GQ2EO2S4dQ1JfE!#@W$e!sH3HO2S4fQ1SO3S4g!sD3SO2S4h!sD&i!sD3LO2S4jQ1JfD!t+%kg01>KS4lO2S4mO2S4nO2S4oO2fAQ4bQ4eQ4of@!s1$gQ4nf?!s1$iQ4mf>!s1$kQ4lf=Q1HO4!s$'!tD,!u_$!#>a%G!#>a/F!#>P2!#>r:!#>i-!#>aEpQ39!#i12!vn$!{5$pQ2iQ33O1S4q!sL4f!sL,3DO2O1S4r!sG0hQ!s72j!sX-5!sv&4l!#b6&O2S4seQ4seg01>gQ4pfGQ2Qg01@0S4t!#@5$@PS4uO2S4vg01AYS4w!}8$uQ1GQ39O4Q2QQ4vQ!s=,LQ4q!s=6OQ3D!s=6U!s=9WQ35O4Q2UQ4v!{A1xO3S4yeQ4yQ4b!#4^+GO2S4zQ1ZfGQ1`O2S4{!#EU%!sH'FO2S4|Q1ZfFQ1cO2S4}O2S4~!sK0EO2S50Q1ZfEQ1dO2S51O2S5!sp1DO2S53Q1ZfD!t:%54O2S55!sK0CO2S56!#Wd%iO2S57O2S58!wF$S59O2S5:O2S5;O2!zf$zQ4{!#_%'!#:%S!#\X'Q4@!#87B!s+$<S5!#ZC&3eQ4D!#Yr4S5=!#Yu$H!u\$fHf>O3!#7{$!tv]!#LI9^!#:uG>!#;q&5>O7S5?!uj+5>!ujI!#]+'f1!#:y%!x,$@O2S5A!#:v%!s8$B!#\y9Q1[fH!v&1O4!x,$~Q5;!s/$|Q4}!v>s4@Q3^!#>\,!xRMC!#_o+4[f1O2!xY:D!xY%G!|%$fGf=!xY~!xYG!#@P'1Q1QO1O3S5E!xl+F!v%-5F!xi[!$//%!xc$c!#@Q0!x`+4z!v&/!xY%52Q5:!s/$0Q51Q5<Q!|7'F!#c-$Ff<!v\~!v\S!#>Y$!vY'G!vY/G!vY[dO2S5H!v\+d!v\:!|>%F!v11!vc&5Q59!s/$3Q54!|>t:!|>[I!|>-B!|>>Jf!#8t&fO2fEf;!x`~4?O7S5K!#5D_4CO2S5LQ!#50:!#Zg+E!uF1!wu&8Q4l!s/$6Q57Q5CQ!#38&DQ1iO2fDf:!ux~!#M1/4Z!uuV\!zk+i!zk:53!u;/O4!#D`4!#=q%g01B9S5MQ2`fH!#Db/G!#DQ2!#Ds:!#Dj-!#DbD5NQ32O2S5O!u;$Q5OQ!$=H'!td+Q5MQ5NQ33O2S5P!sO&PQ!$=E,!sO24O2S5Q!sO&QQ!$=L,!sO2:O2S5R!sO&R!tI>AO2S5S!sO&S!#R:$2!#EF05TeQ5Teg01C>Q5NQ2QQ4t!#U+$O2S5UQ4w!#U:%32Q1`!#DH$!s=03Q1c!s=64Q1d!s=6:!sk9AQ1iO4S5VQ2UQ5UO1S5W!#E;,5XO2S5YeQ5YQ1HQ4leQ4leg01DHQ2`fI!xc0H!xR3!xt;!xk/!xcDQ5WO2S5ZeQ5ZQ4bg01ERS5[Q1ofKQ2`fJ!tR0I!tA3!tc;!tZ/!z7F\Q4wg01F[S5]Q2OQ3?Q2WO4S5^O4S5_Q1YQ!tb'!sR$Q!sM&>!sM&`O4S5a!sM<?Q2hO4S5bO4S5c!#G@%d!#G6$!yp%1kfI!$8d$5eO2S5f!#bB$fI!#bA$4EO2S5g!#G]f!#j|Dg01GbS5hQ!#<V%!#Z_$!tj$iO3S5j!#<S'k!#4OO3e!uc,1!sw&!s'$m!#{V:J!#H_$Jf@!#4]&S5n!u{\!#Gn,!u{@!up3mO2S5oO3S5pQ49Q!#mT'S5q!uvP5A!xC&1!sz&r!xF&s!#?;=J!uv'S5t!#7X+!#4?&!#ho$5\!#ho$5u!vt&vO!#hr&5u!yW,O2S5weg01HES5x!s\$?O2eQ2Op-0g01IKS5y!zq&5^O3g01IhS5z!{7'g01JmS5{!sI-S5|O4Q!ss%5|O2n!$F2&20101eQ5_eQ4bQ5aQ5d!#hR%FQ!#Ht&!v+&G!#k7,!#p0&012!#W{$|!sK&F!sK2Q5IQ!#@&&G!#@&$!#IBf!#?c,!y9I48O3!y'0!y$QL!y$,!uU0!#@JBG!uf1O4!vB&[O2Q4NfF!#oE$!y<5;O2S5}!#nj%!y9'}!wG4e!xA&3>!y6+Q!y1,`O3Q!y+,Q!y#,`O3S5~!y#,~!y#6a!y#%c!#BE%1YQ5fQ5gO!#vA'l!|'%60Q!$1F%1KJS61!t=%1JQ5e!#sx%Q2hO3S6!u?$!#Bdn]Q5>!#hoD5kQ5q!#h:K3dQ5@!uZ%5mQ5s!#go3Jf@!#go&Q4bQ60Q62!uJ3g01LJS63!t[&!$01F5iQ49Q5o!$01AQ60f0!tL%g01Lh!xJ&eQ1xQ!#6o~!#6o/5j!#6o%2RO2S64O3S65!|j^!#6l%Q5l!sx$!|f:Q!#6U&Q3qg01N8S6!#pa,x!|4&!#pi&!th$7Q3y!#B?%66Q3l!#jn$NR!#q@34Y!$'},!v^4!x7P48Q49Q64!x7D7!x7'O4Q!$YQ-J!#8i$68Q!$YE/Q68Q3!$YF%f9f1g01!#9V+kfK!s\&9!$KN$f1O2S6:O2S6;Q1ZQ6:!si$9!si$S6<O2S6=!{M%!sG2!#pN&S6>Q3wQ6;Q6=!sJ3!#ur-RO1S6?O2S6@O2Q3zQ6;O1!#x9?Q6:Q6:!#uT%6:O2Q6<Q6@!#x<9kQ!#x<Dk!sS&!$2q41k!$2q8Q69!uc$!tR%9O2Q3mQ6?Q47!#v}$f0O4Q6>!s~'!~=4O[!t/$LQ1Bf2O2f!y;+O4S6A!#5#Z!}1@jQ49Q!$CE%!$iV%2S6B!#@q&6C!sfA6BQ3YQ65!#v{'!#66B!swI5p!#wtKi2B4__x!wN%!xN+!{#'0!{#&D!$`-$Zf1!z'$D!zO+!sQ&5l!$`r$Zf2Q5rO2!#315Bf0!{l&3O2fM!$`d$212=i2C3Hx!},%CO2i2D2Hx!t]$D!ya%O8!#Sa&5w!|&$!#:z%Q!#:u-v!xp$P9Q1eQ1m!$0%%!#;+%!#=&%!#<b+3?O4!#=/4b!#=/:bO3S6E!#=/'6E!#=/5ce!#U_'g01PY!sm+!#Qq$!sp$O2S6FQ5^Q2QQ6FQ5`!s/'bQ2UQ6F!#M|&S6GO4S6HeQ6Hg01Qcp,2fxQ1og01S0S6IQ2uQ2Q!$HK$!s/-UQ2O!sj%S6JQ2QQ1:Q4u!v7$TES6KQ3;O1!s>-Q6KQ3BO1Q2U!s9'!se'LQ4xQ5XQ6GfK!#Oq%J!#P:2!#P\:!#PS-!#PK6S6MQ2b!#PL$Q24Q26fLQ2>g01UKQ36Q2?O1S6!#UK$uQ2i!$P\%!s4+!$/o&!s9&39!sB-s!sP0t!s40u!s40v!s40w!su,D!s=,2j!s=,6Q2IO1S6O!sN7m!ss/2n!s40o!s40p!s40!uO02r!s4'g01VUS6Pg01W^Q3BQ1RO2Q4qO2!sT-!uS02u!sb-XgQ2IQ6PQ35Q36g01Z0S6Q!#4L$1!}l$!s^%!uB+2iQ2x!su0y!s40z!s40{!s40|!s40}!s40~!s4/30!s40!x/$U!z3%3!s$aS6R!#z-$ZNS6Sg01[U!$WM&x!u}$;Q36!#Ht'1O2!#y%$6SO1O3S6TQ1pQ3A!tl%!#\J2F!$l89!s%~!s%Xh!$ja6!s$/S6U!s73VO1!s$aS6WO1S6X!#_f8FQ!tA$!#_k7FQ6VO1S6Y!#_s7!sx-5V!sF31q!w\&6W!tR%Z!sj5!#Dy&!sB8r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=82j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9!vw92!vw92!vw92!vw92!vw92!vw92!vw:y!s=9z!s=9{!s=9|!s=9}!s=9~!s=830!s=9!zp&!#h4-!s$c!t2$]Q3?!s/'>!s8-UQ5]!#5[$[!sR'!#@;$5]O2S6!#e[&!s]%3?O!#66$\O1O3Q6[!sU&!s%&uQ1BO2S6]Q45O2S6^Q4uO2S6_Q4wQ!s4$!s/$]Q45!uh$u!uh$;Q1[O4!$<n,3B!v6%!s^B9Q1lO4!#Wp$3;!tg&_!#9B%9S6`Q4`Q27Q4tg01\\S6aQ3K!$:_$2S6b!sy$!s9+Q!sU$O4S6cO2Q1CQ6bg01]fQ1oQ!#BL%hQ6JQ6Lg01^hQ24!#AU$g01`!x#$6MO2Q6GO5Q!$;l&8Q6cO3dQ3bQ27Q19Q26O2f4f3!%$2%L!$sT-g01`US6dQ2`fL!#kx/!#B[%!#BB+!#Bd:!#B[-!#kxD6eg01a[Q6`O1S6f!%'6$YQ2N!#H$%!$yV$1b`g01ciQ4xg01e2O2Q6!%0P$2WO3S6g!$8N%!$s`$N!$x-0E1rpB112E!uV%f6S6hQ1ofMQ6eQ6`O4!$vA1LQ26fMQ!$~z43fQ!t}$g;!t}&iO2O1g01h>S6jQ6efMg01iF!sD&kO!$vH&!#Kh$i2F1RpB012FO2!$wi/!w6%M!w60L!v}3!wG;!w>/!w6FlQ!w+0!vY2O!$w;3E!to$!vO$NQ6l!vO7MQ26fN!vO:lQ!vE%Q6jQ6lfNQ!v64!v1%!$zr=NQ25fO!t-32ZQ2AfO!$z8%M!$zs3J!#d<+!$zs@LQ2GfI!$zsFK!sy-!$zs8P!$zsDf0!xd0O!xd0N!xS3M!s73L!x}1fJ!xdHm!xd@Q!xd?PQ6m!xd7OQ26fP!xd:m!xd/mfP!xd5!ux,P!ux0O!ug3!v1;!v$/!uxFnQ6ff1!ux51D!%7t$Q1DfR!u~?QQ6n!u~7PQ26fQ!u~11!u~'n!u~/nfQ!u~3!{\>RQ25fS!{\9S!zy&Q!{\4N!{\KPQ2GfM!{\GO!{\DT!{\H!x\%R!x\0Q!xK3P!s73O!xu1fM!x\FQ6ff3!xY86!xY'U!xY?TQ2`fS!tw0R!tf3!u0;!u#/!zUFo!yi7SQ26fT!xi14!yi'o!yi/ofT!yi4!ul57!ul'V!ul?UQ2`fT!ul0S!u[3!u};!ut/!ulFp!ul7TQ26fU!ul15!ul'p!ul/pfU!ul1!|U>VQ25fW!|U9W!{r&U!|U4R!|UKTQ2GfQ!|UGS!|UDX!#k]$q!|XD!xM29!xM$!s^2!xG-XQ2`fW!xG0V!x63U!s73T!xq1fR!xGHr!xG7WQ26fX!wI18!xG'r!xG/rfX!xG2!u;+YQ2`fX!u;0W!u&3!uL;!uC/!u;Fs!u;7XQ26fY!u;19!u;'s!u;/sfY!u;/!zZ>ZQ25f[!zZ9[!yw&Y!zZ4V!zZKXQ2GfU!zZGW!zZD\!#81H!wq$[Q2`fZ!wq0Y!w`3X!s73W!x21fU!#86G!wn5[Q26f\!vr1<Q!$^2'[!te0Z!tT3!tv;!tm/!yXFt!x~/tf\!x~1!t~0\Q26f]!sB$S6u!s=+=Q2@Q2Af]!x:&[!xu4X!xu8S6v!#v{+!t7$!s{0!u~+\!u~0[!um3!v7;!v-/!u~FwQ6N!u~+wf]Q6T!u~;]Q26f^!w~1>!u{&^!u{&\!u{4Y!u{8!zd%ef0O1Q6vQ28Q29Q3h!{4$6!s+$!tI0_f0f`!tH1@!tH&`!tH&^!tH4[!tH:0127f1Q25f0O6!t72^Q25f_!t81?!t8&_!t8&]!t84Z!~N92[Q2\!uL'@!uL5aQ25fb!yo&x!s=+Bf0Q2Afb!t=&`!t=4]!t=1S6y!uR4Z!uR6`Q25fa!uR1A!#4z%a!t;&_!t;4\!uR8g01jJ!#63:bQ25fc!t71!#63&c!t7&a!t74^!#63J`Q2Gf]!$d_$6zO2S6{!#69?_!t#,S6|!#6<9d!#6<BfBQ4b!}g'!ws-Q2ZQ!wG+!tL,1DfBQ2EO2!vw+2Gf\!u'&}!#7k$S6~!sW3HO2Q2JO3S70!sA3L!sr&e!vH01O3S71!uG01Df!#|r%Dfc!uM5S72O2S73O2S74O2f0Q4bQ6~Q74g01jdS75!tB+1MQ2NeS76O2S77!#4I+a!#4I/`!#482_!s73^!s-&]!s-&\!#4IF78g01kBS79Q6RQ76!#;i$!vm%Q6}f_O2O1S7:f>Q76O!$|;$9Q7:O2O6!v$&77Q7:O!%&1$9!s`'zf`O2S7;O1!s;$CQ19!#Rt$!zT$2Gf^!#<~,!|`%g01lGS7<!uK$!so%JQ7;Q6{!$}Y&9!w$%Q1JO2S7=!s:$!$7-4!$,/-!$6dCg01ldQ!$@J$5EO3S7>Q6BO3Q3`!$7,%6BQ7>!$_/'!$6oE!$':'!%Wa$kQ2Gf!$bT$S7?!yI%kf1Q7?!yJ&!$&n,faf^!$;=&O8Q1DfC!{E$f0O6i2G1A!sA$GQ4bQ70Q73Q!y]/P!y]%@O2S7A!y]&78Q!xH&@!xH&2Jf>Q7@!x9+2!vj$B!x<,A!|%$!#6O&J!x,/2J!wr'Q7B!tl&H!tl%!tg-1Q72!tg0X!tg%CO2S7D!tg4C!z1+g01mGS7EQ2I!#4Y$!#{i&!sG$S7Ff>Q7C!zC,F!zC/DQ7F!zC/!sm+_!sm,S7GO2S7H!zS5ef!%nT-7I!zT,Q!zO3HQ6|Q7=!$I4$Q7G!xY+f0Q7I!s]&!%I>_!$N-1!u|,3S7JQ3`Q4;Q!$H<+!zWH!zN/f0!sy,Q1ef0!#5?,!zN&f0f`!%4j'7Hg01nP!ua&!$E-oG!%@Kb!v?'6VO1S7KO2Q49Q7J!v2+!sc?7J!%0]+6Y!%0]'!$FBOH!$6/'7K!~5%!z'-LO2Q1ZQ7L!t,%!$Fa2`fV!~J+2O6!~N+L!|`/f:!$bj+i2H3Hms!s?$!%lx%!s2/i2I4__r!u,%I!ty$Hi2J4Hinv!s4$J!$=;$n211100001012!s/$0!#GP$4i2K3Hfr!s3$K!sSEL2H!#l6$L!sRC!#=s%!sL&0!sL-!%r&$i2M1e!u-$Mi2N4Hsok!s4$Ni2O3Hfb!s3$Oi2P3Hv!s3%Pi2Q5Hpin!v,%Qi2R4Hsc!$9k$Ri2S3Hs!v$%SQ2@!vn+4Q26!s3/!#QI;D!#4>$o]O1fE!#BC21Jg0212O1Q2AfE!#:t%C!#BJ3@!#BJA!%mV$M!#@L'BQ2Gf?!%nb=P!#@F%!s>3X!#@C'A!#Qw4!#sF+Q!%m>-2R!&#[+2R!%jA%!sF%V!sO1T!sO-T!sO0M!s/'X!s/'PQ!%m^2Q2WO!&%7&!#D3$F!#SIDei2T2WN!s5$Ti2U3Cb!%T;$Ui2V3Cn!$?4$Vi2W3HnF!s3$Wi2X3H!sM&Xi2Y3H!sM&Yi2Z3Hh!{j%Zi2[2Hh!s2$[i2\3HF!{&%\i2]3H2!zo%]i2^3H1!s3%^i2_3H2!%]6$_i2`3H18!s3$`i2a2H!u+%ai2b4byte!s4$bi2c2!tN&ci2d4hav!s@%di2e4hold!s4$ei2f2!tP&f!s+$Fi2g1M!s1$go").
Qed.

(** have = 0 at the head: up to in()'s entry (a0 = in_desc off FR + 120, a1 = &next, ra = sto_R, s0 = bits) *)
Lemma sto_call : forall (M : word -> option byte) (R : bvmap 5 word) (FR CP bits : Z),
  getr R 2 = zw FR -> getr R 10 = zw bits -> getr R 21 = zw 0 -> cell DPImg.psegs M (FR + 120) 8 CP ->
  getr R 23 = zw AddrP.f_ib_in ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 <= bits < 32 -> 0 < CP < 2 ^ 63 ->
  exists R', msteps DPImg.psegs (mkst R (zw sto_H) M s6p_rom) (mkst R' (zw AddrP.f_ib_in) M s6p_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (FR + 128) /\ getr R' 1 = zw sto_R /\ getr R' 8 = zw bits
    /\ (forall q, reg_in q [1; 8; 10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR CP bits H2 H10 H20 C120 H22 HFR HFRa Hb HCP.
  unfold sto_H, sto_R. symex_pc_lit.
  symex DPImg.psegs isI_C 10%nat [false] [RVal (EVar 34%nat)]
    [(2, EVar 32%nat); (10, EVar 33%nat); (21, ELit 0); (23, ELit AddrP.f_ib_in)]
    [(32%nat, 2^63); (33%nat, 32); (34%nat, 2^63)]
    NoRegions [FR; bits; CP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x224))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-CALL" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

(** in() answered 0: have = 0, then the in_fail stub *)
Lemma sto_ret_fail : forall (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', msteps DPImg.psegs (mkst R (zw sto_R) M s6p_rom) (mkst R' (zw (addr! (AddrP.f_inflateBack + 0xe94))) M s6p_rom)
    /\ (forall q, reg_in q [21]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R H10. unfold sto_R. symex_pc_lit.
  symex DPImg.psegs isF_C 5%nat [false] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrP.f_inflateBack + 0x238))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-RF" G end.
  exists R'. split; [exact Hms| fr_done Hfr].
Qed.

(** in() served n > 0 bytes (next = INP): the byte, back to the head (bits <= 16, from s0) *)
Lemma sto_ret_h : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold bits n nx byte : Z),
  getr R 2 = zw FR -> getr R 18 = zw hold -> getr R 22 = zw bits -> getr R 8 = zw bits -> getr R 10 = zw n ->
  0 < FR < 2 ^ 63 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 16 -> 0 < n < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (nx + 1 <= FR + 128 \/ FR + 136 <= nx) ->
  cell DPImg.psegs M (FR + 128) 8 nx -> cell DPImg.psegs M nx 1 byte ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw sto_R) M s6p_rom)
                (mkst R' (zw sto_H) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1))) s6p_rom)
    /\ getr R' 18 = zw (hold + byte * 2 ^ bits) /\ getr R' 22 = zw (bits + 8) /\ getr R' 10 = zw (bits + 8)
    /\ getr R' 21 = zw (n - 1)
    /\ (forall q, reg_in q [8; 10; 11; 18; 21; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR hold bits n nx byte H2 H18 H21 H8 H10 HFR Hh Hb Hn Hnx Hby HnF Cnx Cby WN.
  unfold sto_R, sto_H. symex_pc_lit.
  assert (P16 : 2 ^ bits <= 2 ^ 16) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Hh2 : hold < 2 ^ 16) by lia.
  symex DPImg.psegs isH_C 20%nat [true; false] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
    [(2, EVar 32%nat); (18, EVar 34%nat); (22, EVar 35%nat); (8, EVar 35%nat); (10, EVar 36%nat)]
    [(32%nat, 2^63); (34%nat, 2^16); (35%nat, 17); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 256)]
    NoRegions [FR; 0; hold; bits; n; nx; byte] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x238))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-RH" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A, zalu_sll_small by nia; f_equal; lia|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; reflexivity|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia| fr_done Hfr].
Qed.

(** ... its last byte (bits = 24): to the check *)
Lemma sto_ret_e : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold n nx byte : Z),
  getr R 2 = zw FR -> getr R 18 = zw hold -> getr R 22 = zw 24 -> getr R 8 = zw 24 -> getr R 10 = zw n ->
  0 < FR < 2 ^ 63 ->
  0 <= hold < 2 ^ 24 -> 0 < n < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (nx + 1 <= FR + 128 \/ FR + 136 <= nx) ->
  cell DPImg.psegs M (FR + 128) 8 nx -> cell DPImg.psegs M nx 1 byte ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw sto_R) M s6p_rom)
                (mkst R' (zw sto_E) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1))) s6p_rom)
    /\ getr R' 18 = zw (hold + byte * 2 ^ 24) /\ getr R' 22 = zw 32 /\ getr R' 21 = zw (n - 1)
    /\ (forall q, reg_in q [8; 10; 11; 18; 21; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR hold n nx byte H2 H18 H21 H8 H10 HFR Hh Hn Hnx Hby HnF Cnx Cby WN.
  unfold sto_R, sto_E. symex_pc_lit.
  symex DPImg.psegs isH_C 20%nat [true; true] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
    [(2, EVar 32%nat); (18, EVar 34%nat); (22, ELit 24); (8, ELit 24); (10, EVar 36%nat)]
    [(32%nat, 2^63); (34%nat, 2^24); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 256)]
    NoRegions [FR; 0; hold; 0; n; nx; byte] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x238))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-RE" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; rewrite ?zalu_sll_small by nia; f_equal; lia|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia| fr_done Hfr].
Qed.

(** the length check ((hold & 0xffff) ^ (hold >> 16) = 0xffff), passed: to the length store *)
Lemma sto_chk_ok : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold : Z),
  getr R 2 = zw FR -> getr R 18 = zw hold -> 0 < FR < 2 ^ 63 -> 0 <= hold < 2 ^ 64 ->
  Z.lxor (hold / 2 ^ 16) (hold mod 2 ^ 16) = 65535 -> cell DPImg.psegs M (FR + 88) 8 65535 ->
  exists R', msteps DPImg.psegs (mkst R (zw sto_E) M s6p_rom) (mkst R' (zw sto_L) M s6p_rom)
    /\ (forall q, reg_in q [10; 11; 12]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR hold H2 H18 HFR Hh Hc C88.
  unfold sto_E, sto_L. symex_pc_lit.
  symex DPImg.psegs isL_C 10%nat [false] [RVal (ELit 65535)] [(2, EVar 32%nat); (18, EVar 33%nat)]
    [(32%nat, 2^63); (33%nat, 2^64)] NoRegions [FR; hold] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x328))) M s6p_rom) R' HR Hfr Hms.
  all: try side. all: try (rewrite Z.lxor_comm; exact Hc). all: try exact Hc.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-CHK" G end.
  exists R'. split; [exact Hms| fr_done Hfr].
Qed.

(** ... failed: strm->msg = "invalid stored block lengths", mode = BAD, to the dispatch (+0x400, +0x124) *)
Lemma sto_chk_bad : forall (M : word -> option byte) (R : bvmap 5 word) (FR S ZP hold : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 18 = zw hold -> getr R 27 = zw ZP -> 0 < FR < 2 ^ 63 ->
  0 < S < 2 ^ 63 -> S mod 16 = 0 -> 0 < ZP < 2 ^ 63 -> ZP mod 8 = 0 -> 0 <= hold < 2 ^ 64 ->
  Z.lxor (hold / 2 ^ 16) (hold mod 2 ^ 16) <> 65535 ->
  (ZP + 56 <= FR \/ FR + 240 <= ZP + 48) -> (ZP + 56 <= S + 8 \/ S + 16 <= ZP + 48) ->
  (S + 16 <= FR \/ FR + 240 <= S) ->
  cell DPImg.psegs M (FR + 88) 8 65535 -> cell DPImg.psegs M (FR + 96) 8 BAD ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 16 -> M x <> None) ->
  (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw sto_E) M s6p_rom)
                (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrP.a_inflateBack_3))
                                              (zw (S + 8)) (Z_to_le_bytes 4 BAD)) s6p_rom)
    /\ getr R' 10 = zw BAD /\ (forall q, reg_in q [10; 11; 12]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S ZP hold H2 H26 H18 H9 HFR HS HSa HZ HZa Hh Hc HZF HZS HSF C88 Cbad WS WZ.
  unfold sto_E, pcb_disp. symex_pc_lit. unfold BAD in Cbad.
  symex DPImg.psegs isD_C 20%nat [true] [RVal (ELit 65535); RVal (ELit 16209); RVal (ELit 16209)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (18, EVar 34%nat); (27, EVar 35%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 2^63)]
    NoRegions [FR; S; hold; ZP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x328))) M s6p_rom) R' HR Hfr Hms.
  all: try side. all: try (rewrite Z.lxor_comm; exact Hc). all: try exact Hc.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-CHKB" G end.
  exists R'. split; [unfold BAD; exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

(** the length store: length = hold & 0xffff (s0 and state + 108); s2 = out()'s descriptor; on to the copy loop *)
Lemma sto_len : forall (M : word -> option byte) (R : bvmap 5 word) (FR S CP hold : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 18 = zw hold -> 0 < FR < 2 ^ 63 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ 64 -> 0 < CP < 2 ^ 63 -> hold mod 2 ^ 16 <> 0 -> (S + 112 <= FR \/ FR + 240 <= S) ->
  cell DPImg.psegs M (FR + 80) 8 CP ->
  (forall x : word, S <= bv_unsigned x < S + 7176 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw sto_L) M s6p_rom)
                (mkst R' (zw sto_C) (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 (hold mod 2 ^ 16))) s6p_rom)
    /\ getr R' 8 = zw (hold mod 2 ^ 16) /\ getr R' 18 = zw CP
    /\ (forall q, reg_in q [8; 18]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S CP hold H2 H26 H18 HFR HS HSa Hh HCP Hz HSF C80 WS.
  unfold sto_L, sto_C. symex_pc_lit.
  symex DPImg.psegs isC_C 10%nat [false] [RVal (EVar 35%nat)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (18, EVar 34%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 2^63)] NoRegions [FR; S; hold; CP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x33c))) M s6p_rom) R' HR Hfr Hms.
  all: try side. all: try exact Hz.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LEN" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

(** length = 0: hold = bits = 0 (+0x4f4), mode = TYPE (+0xb48), to the dispatch *)
Lemma sto_len0 : forall (M : word -> option byte) (R : bvmap 5 word) (FR S hold : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 18 = zw hold -> 0 < FR < 2 ^ 63 ->
  0 < S < 2 ^ 63 -> S mod 16 = 0 -> 0 <= hold < 2 ^ 64 -> hold mod 2 ^ 16 = 0 ->
  (S + 112 <= FR \/ FR + 240 <= S) -> cell DPImg.psegs M (FR + 64) 8 TYPE ->
  (forall x : word, S <= bv_unsigned x < S + 7176 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw sto_L) M s6p_rom)
                (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 (hold mod 2 ^ 16)))
                                              (zw (S + 8)) (Z_to_le_bytes 4 TYPE)) s6p_rom)
    /\ getr R' 18 = zw 0 /\ getr R' 22 = zw 0 /\ getr R' 10 = zw TYPE
    /\ (forall q, reg_in q [8; 10; 18; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S hold H2 H26 H18 HFR HS HSa Hh Hz HSF C64 WS.
  unfold sto_L, pcb_disp. symex_pc_lit. unfold TYPE in C64.
  symex DPImg.psegs isD_C 20%nat [true] [RVal (ELit 16191); RVal (ELit 16191)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (18, EVar 34%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64)] NoRegions [FR; S; hold] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x33c))) M s6p_rom) R' HR Hfr Hms.
  all: try side. all: try exact Hz.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LEN0" G end.
  exists R'. split; [unfold TYPE; exact Hms|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.
End FXG.
