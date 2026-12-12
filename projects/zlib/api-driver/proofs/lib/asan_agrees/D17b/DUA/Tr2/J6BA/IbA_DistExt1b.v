(* ZIB_A, arm group LEN (g-residue,           ): NEEDBITS(extra) for a distance code's extra bits on the dsl ASan
   image, in the footprint form (the loop head part derived from IbA_LenExt1b by                     ).
   zlib 1.4 (G, subagent of           ,           ; paths by                      ): dx_H = + 0x1e8c, dx_R = + 0x1e9c,
   dx_P = + 0x1ea8. The loop keeps &extra's shadow address in a3 (IbA_DistExt1a.dx_entry loads it; in()'s return
   reloads it from frame 344).
   - dx_have: from the loop head dx_H with have != 0 to the pull dx_P;
   - dx_call: have = 0: in(in_desc (frame 432), &next) through s10, ra = dx_R;
   - dx_ret_ok / dx_ret_null: from dx_R: a3 := frame 344, then on to dx_P when in() served, else to the in() failure
     stub + 0x2720 (so the return path writes a3 as well as s5);
   - dx_pull: from dx_P one byte off next (its shadow: 0, or a partial granule the byte lies in), &extra's shadow
     checked through a3, hold += byte << bits, bits + 8, have - 1, a0 = extra (through frame 40); bits >= extra
     goes to IbA_DistExt1a.dx_D, else back to dx_H. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbIn6a IbA_LenFast2a IbA_DistPre IbA_DistExt1a.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_IbA_DistExt1b () := KReplay.lz_vm "#$L[C56Stdlib6ZArith6BinInt1Z=pow_le_mono_rK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI3!sKG1!u&<>pow_pos_nonneg!sN<2lt!uG@!t0=2le!sB<3powI!s}+4Init5Logic4True00!s_<:pow!u%'4!sJ&9micromega9SatDivModCZ_div!sP&!uZC3div!sC=add!sC=sub!u>83and00K!sA72eq01!s[29Datatypes:comparison!u}>7!sL%eK!sm;4list01I!vB5:ZM!s1';!s|%Proof00I!srA0K!sr56VarMap1t!uG/!y;60I!sb?!t$75Tauto8GFormula04!sh6=Ring!uC+7!sQ'0C!su;5eKind!u^=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!xy@CZ!sT$Checker_sou!vG?bool!{D4!sF31I!{d;0!tZA=!tZ0C!yQ<4find!{hB2K!{hM2!wRD5Psatz06!sOK2!tl<3nat!sEC1!u2N1!}T@3!sD@2!}6F8!{1E!uD=6option!t7H5!{wI3!t^E3!t<F3K!#7c;!#:w<7div_pos!tQE7!#<%=N02!t0<Bdiv_lt_upper_boun!#9y=mul!tXE5C<9OSSVerify6!yJ$s4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr24J6BA7IbLib6a?shadow_of_range!w0F6!~l9or00C;!tia7S!t\$A3SHB!srk9!uX+C!u-76eq_ind!vsc3D6A9!t@%Sym=!vt,div!t&q7sh_byte!s|g6Segs6a8s6a_segs!#869x!xHm7addr_okI45stdpp9bitvector;definitions2bv!#@T=!#43&0C8!tcT8PropExec3rdnC9!sfT2E1:SymEx2Expr2zw!#6%C1C4ELinuxProcessSemantics?!s<26BvBase=bytes_le_to_Z!sc;5Riscv7Prelude5bvmapI!uEU4LibA5ExecF7mstepsF!vua4mkst!zYn7s6a_rom!#63<leb!u#V7CatExec6w!w5$!wjSZ_to_le!}?$s!vN`getrK!{sD1!#:|7!#My$1!{,Y9!{,%Tac6reg_in!#D3A2!#CE'!wI&:!s,%_dec;Z_le_gt_dec!}m26Specif7sum!#EB$!#Pt<gt!#7H78!#7H$_r!#K_=N00C!vc@;bv_unsigned!sPA5bv_eq!sJA4BvWf!u?<6eq_dec!uC83no!#T4,5Lists7ListDef6Forall02I!x?X6!x?%8sidecond00C!snac_denot!yuc3mkEC!#GE;app!z~dNoVals!smc2F0!uadF0'K!x'i5K!#:;b4e!#IB$!t^i3!sn`6region01!uLj:!snj1!v<j1K!#=>?5Instr;branch_!sX$2!sXT!y$k3!~uZMemRel<cell_read_at!#OHH!#N><6modulo!sF=of_nat!sF<9mod_small!#VZ5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!#:w8!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#HJ;3nat!#cT>add_0_r!#H$de!#NQq<sh_apart_sub!t%q6sh0_rd!#=mB1!#<}_9scs!#<~h=!t^%_o!{t%!stb7pins_ok!#bA<prod00I!#4kh!#c1=!t6$1!z8ev!v2d8vb_go!#?ye8f!soj7rg!so$I!#=[f!#E-`7flat_ok!#DA<snd!t0`6sok!t/@fst!#OWJ>Riscv!sE+8store_ok!#:Q<to_na!}[d>symex_!t='!#Z72Peano2l!#v^54Znat5Nat2Z6inj_le!#8?A7!#;a%!zjd!yy&!zjW!#W,,6acc_in!ska<rng_acc_litZ!#f|@mo!#eg<=mod_pos!#f6A!sM$neg!sM25!#<n$PreOmega1Z;div_0_r_ext!sL>mod!sL'!#n\J4!#g]=3Pol!#V>-!#w{53!t6K5!sOK7!#gnE7!#ibD4!#bo75False!#45Z7!zp%F7accs_ok!sla8run_accsC=!zoU!#k\3=IbA_DistExt1b3FXG5dxL_C!}Rc4RVal!skc;entry_state!#6Z;6length!vsa<symexF!#zZ$!#N`_9sym!u$%!#Q1k@!#NwF5aluop!#S;Z!tB4<!#=N`s!x$$00K!slg1I!wWj!#?,`3run!#?n`reg!~^]!v3+_reg!#B}dchanged!sndsr_pins!uJ`5sr_i!#B`ainv!vyc4s_pc!sh`9mem!#MI^!v-+_log!#kG72ex01!#i';tra!wQb6sr_ge!u5Z!#3L-zaluC3!#iI$7tactics<f_equal_hel!#eZV3J6S7InflMem>zalu_sll!#Z+$!#><E!#Ngd6szwrap!w#]Aux>!sj%32!#\4%!#Uno:addr_slow!#^@<4land!#aAS!#9Nj;!$ApBmod!$Ap1!#Bo7proj!$/&<6leb_le!#acH6!smAgt!#BGy4dx_P!$0%g!t&0a4dx_D!s~zHC>!v&yPull7dxp_mem".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
(* A08 speed kit v1 (            , shared with         ): TEXT-LOCAL symexF access-goal fast path, word for word the
   replay-free         IbA_Cl1a.v hooks (its l.41-83). Profile of IbA_DistSym2a.ds_link (round p6): symexF_acc 60% of the
   sentence (250 calls, every rng fact tried with lia). The hooks try only the rng fact whose base occurs in the address. *)
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (shadow_of _), _) => rewrite ShadowSym.shadow_of_div; symexF_acc_div
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [zaluw] => idtac
      | ?X / 2 ^ 3 + ?c =>
          lazymatch goal with
          | |- acc_in ?RNG (_, ?n) =>
              match goal with
              | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
                  lazymatch X with context [P] => idtac end;
                  apply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len E n (Z.of_nat n));
                    [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
              end
          end
      | _ =>
          lazymatch goal with
          | |- acc_in ?RNG (_, ?n) =>
              match goal with
              | H : rng RNG ?lo ?len |- _ =>
                  lazymatch E with context [lo] => idtac end;
                  apply (rng_acc_litZ RNG lo len E n (Z.of_nat n)); [exact H | reflexivity | lia | lia]
              end
          end
      end
  end.
Local Ltac symexF_acc_hook ::=
  lazymatch goal with
  | |- acc_in ?RNG (zw (?X / 2 ^ 3 + ?c), ?n) =>
      match goal with
      | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
          apply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len (X / 2 ^ 3 + c) n (Z.of_nat n));
            [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
      end
  | |- acc_in ?RNG (zw ?E, ?n) =>
      match goal with
      | H : rng RNG ?lo ?len |- _ => apply (rng_acc_litZ RNG lo len E n (Z.of_nat n)); [exact H | reflexivity | lia | lia]
      end
  end.
(*      (           's              block, copied word for word by             's A08 kit): text-local OPEN form of E1/SymEx2F.symexF, word for word except that its six side assertions are
   left open (first branch idtac) and closed by their own sentences `6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb.
   2: sfo_pins. 1: sfo_sc.` (the branch tactics word for word), so no ENGINE sentence is over the      gate. *)
Local Ltac sfo_sc := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac sfo_pins := cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sfo_vb := cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sfo_fb := cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac sfo_sok := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac sfo_acc := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac symexF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    let accs := eval vm_compute in (run_accs segs C fuel true dirs rds ss0) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hacc := fresh "Hacc" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | assert (Hacc : accs_ok RNG EE accs);
                [ idtac
                | let Haccs := fresh "Haccs" in
                  assert (Haccs : run_accs segs C fuel true dirs rds (entry_state pcz pins vbx (length pvals) sok)
                                  = accs) by (vm_compute; reflexivity);
                  destruct (symexF_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                            ss1 scs RNG
                            ltac:(vm_compute; reflexivity)
                            ltac:(reflexivity)
                            ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                            Hsc Hpins Hvb Hfb Hsok
                            ltac:(rewrite Haccs; exact Hacc))
                  as (R & HR & Hfr & Hinv & Hms);
                clear Hsc Hpins Hvb Hfb Hsok Hacc Haccs;
                let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
                change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
                cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
                symex_cbn_in Hms; symex_pc_lit_in Hms
              ] ] ] ] ] ]
    end
  end.

Local Ltac lia_hd :=
  first [ lia
        | match goal with H : lhd ?P |- _ => let A := fresh in assert (A : P) by exact H; lia end
        | match goal with H1 : lhd ?P1, H2 : lhd ?P2 |- _ =>
            let A := fresh in let B := fresh in assert (A : P1) by exact H1; assert (B : P2) by exact H2; lia end ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia_hd ]
  end.
Local Ltac sh_sep1 :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450880 + 1 <= _ \/ _ =>
      replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia; sh_sep
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?szwrap64_small, ?szwrap32_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.
Local Ltac regv HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q;
  first [reflexivity | f_equal; rewrite ?szwrap32_small, ?szwrap64_small, ?zalu_sll_small by nia; lia].

Definition dx_P : Z := (addr! (AddrA.f_inflateBack + 0x1ea8)).   (* the pull *)
Definition dx_R : Z := (addr! (AddrA.f_inflateBack + 0x1e9c)).   (* in()'s return *)
Definition dxP_C : cfg := CFG [] [] [] [dx_P] [].
Definition dxI_C : cfg := CFG [] [] [ELit AddrA.f_ib_in] [AddrA.f_ib_in] [].
Definition dxN_C : cfg := CFG [] [] [] [pcb_innull] [].
Definition dxL_C : cfg := CFG [] [] [] [dx_D; dx_H] [].

Lemma dx_R_ret : ret_ok (zw dx_R).
Proof. unfold dx_R, ret_ok, v_jalr, jalr_tgtZ. apply bv_eq. vm_compute. reflexivity. Qed.

Lemma dx_have : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (have : Z),
  getr R 21 = zw have -> 0 < have < 2 ^ 31 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw dx_H) M s6a_rom) (mkst R' (zw dx_P) M s6a_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros RNG M R have H21 Hhv. unfold dx_H, dx_P. symex_pc_lit.
  symexF_open s6a_segs dxP_C 5%nat [true] (@nil (option expr)) [(21, EVar 32%nat)] [(32%nat, 2^31)]
    NoRegions [have] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1e8c))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DXV" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  intros q. first [exact (Hfr q) | apply Hfr; reflexivity].
Qed.

Lemma dx_call : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA NF CP : Z),
  getr R 9 = zw FA -> getr R 21 = zw 0 -> getr R 23 = zw (NF + 32) -> getr R 26 = zw AddrA.f_ib_in ->
  0 < FA < 2 ^ 59 -> 0 < NF < 2 ^ 47 -> 0 <= CP < 2 ^ 63 ->
  cell s6a_segs M (FA + 432) 8 CP -> rng RNG FA 472 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw dx_H) M s6a_rom) (mkst R' (zw AddrA.f_ib_in) M s6a_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (NF + 32) /\ getr R' 1 = zw dx_R
    /\ (forall q, reg_in q [1; 10; 11; 12]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA NF CP H9 H21 H23 H26 HFA HNF HC C432 Rf. unfold dx_H. symex_pc_lit.
  symexF_open s6a_segs dxI_C 10%nat [false] [RVal (EVar 34%nat)]
    [(9, EVar 32%nat); (21, ELit 0); (23, EVar 33%nat); (26, ELit AddrA.f_ib_in)]
    [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^63)]
    NoRegions [FA; NF + 32; CP] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1e8c))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DXC" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; unfold dx_R; reflexivity| fr_done Hfr].
Qed.

Lemma dx_ret_ok : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA SX n : Z),
  getr R 9 = zw FA -> getr R 10 = zw n -> 0 < FA < 2 ^ 59 -> 0 <= SX < 2 ^ 60 -> 0 < n < 2 ^ 31 ->
  cell s6a_segs M (FA + 344) 8 SX -> rng RNG FA 472 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw dx_R) M s6a_rom) (mkst R' (zw dx_P) M s6a_rom)
    /\ getr R' 21 = zw n /\ getr R' 13 = zw SX
    /\ (forall q, reg_in q [13; 21]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA SX n H9 H10 HFA HSX Hn C344 Rf. unfold dx_R, dx_P. symex_pc_lit.
  symexF_open s6a_segs dxP_C 5%nat [false] [RVal (EVar 34%nat)] [(9, EVar 32%nat); (10, EVar 33%nat)]
    [(32%nat, 2^59); (33%nat, 2^31); (34%nat, 2^60)]
    NoRegions [FA; n; SX] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1e9c))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DXO" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (13%bv : reg) as A; rewrite A; reflexivity | fr_done Hfr].
Qed.

Lemma dx_ret_null : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA SX : Z),
  getr R 9 = zw FA -> getr R 10 = zw 0 -> 0 < FA < 2 ^ 59 -> 0 <= SX < 2 ^ 60 ->
  cell s6a_segs M (FA + 344) 8 SX -> rng RNG FA 472 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw dx_R) M s6a_rom) (mkst R' (zw pcb_innull) M s6a_rom)
    /\ (forall q, reg_in q [13; 21]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA SX H9 H10 HFA HSX C344 Rf. unfold dx_R, pcb_innull. symex_pc_lit.
  symexF_open s6a_segs dxN_C 5%nat [true] [RVal (EVar 33%nat)] [(9, EVar 32%nat); (10, ELit 0)]
    [(32%nat, 2^59); (33%nat, 2^60)]
    NoRegions [FA; SX] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1e9c))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DXN" G end.
  exists R'. split; [symex_pc_lit; exact Hms | fr_done Hfr].
Qed.

Section Pull.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA NF S e hold bits have nx byte P L : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H23 : getr R 23 = zw (NF + 32).
  Hypothesis H24 : getr R 25 = zw SHB.
  Hypothesis H26 : getr R 27 = zw hold.
  Hypothesis H18 : getr R 18 = zw bits.
  Hypothesis H21 : getr R 21 = zw have.
  Hypothesis H13 : getr R 13 = zw ((S + 116) / 2 ^ 3 + 2147450880).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HNF : 0 < NF < 2 ^ 47.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis He : 1 <= e <= 15.
  Hypothesis Hh : 0 <= hold < 2 ^ bits.
  Hypothesis Hb : 0 <= bits < e.
  Hypothesis Hhv : 0 < have < 2 ^ 31.
  Hypothesis Hby : 0 <= byte < 256.
  Hypothesis HP : 0 <= P.
  Hypothesis HL : 0 < L.
  Hypothesis HPL : P + L <= 2 ^ 47.
  Hypothesis Hx : P <= nx < P + L.
  Hypothesis DPN : P + L <= NF + 32 \/ NF + 40 <= P.
  Hypothesis DNS : NF + 40 <= S \/ S + 7176 <= NF + 32.
  Hypothesis DNF : NF + 40 <= FA \/ FA + 472 <= NF + 32.
  Hypothesis AmF : LayoutA.amem_rng FA 472.
  Hypothesis AmN : LayoutA.amem_rng NF 64.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmP : LayoutA.amem_rng P L.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis Zp : shz s6a_segs M P L.
  Hypothesis Cnx : cell s6a_segs M (NF + 32) 8 nx.
  Hypothesis Cby : cell s6a_segs M nx 1 byte.
  Hypothesis C32 : cell s6a_segs M (FA + 40) 8 (S + 116).
  Hypothesis C100 : cell s6a_segs M (S + 116) 4 e.
  Hypothesis WN : forall x : word, NF + 32 <= bv_unsigned x < NF + 40 -> M x <> None.
  Hypothesis Rf : rng RNG FA 472.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis Rn : rng RNG (NF + 32) 8.
  Hypothesis Rp : rng RNG P L.
  Hypothesis Rpsh : rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).

  Definition dxp_mem : word -> option BvBase.byte := wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 (nx + 1)).

  (** one byte off next (zlib 1.4: &extra's shadow address is kept in a3; &extra is reloaded from frame 40) *)
  Lemma dx_pull :
    exists R', mstepsF s6a_segs RNG (mkst R (zw dx_P) M s6a_rom)
                  (mkst R' (zw (if e <=? bits + 8 then dx_D else dx_H)) dxp_mem s6a_rom)
      /\ getr R' 27 = zw (hold + byte * 2 ^ bits) /\ getr R' 18 = zw (bits + 8) /\ getr R' 21 = zw (have - 1)
      /\ getr R' 10 = zw e
      /\ (forall q, reg_in q [10; 11; 12; 18; 21; 27]%bv = false -> getr R' q = getr R q).
  Proof using H9 H23 H24 H26 H18 H21 H13 HFA HNF HS He Hh Hb Hhv Hby HP HL HPL Hx DPN DNS DNF AmF AmN AmS AmP ZS Zp
              Cnx Cby C32 C100 WN Rf Rs Rsh Rn Rp Rpsh.
    ltac2:(KReplay.run1z (kr_t_IbA_DistExt1b ()) [] "#<u6p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp'2p'3g0000g000WS10g0015S11g001ZS12O1O1S13p,4bitsQ!sG$2?S14Q!s%&!sH&5O1S16O1S17g002dS18Q13Q10!sK/9O2S1:g003LS1;g003hS1<Q13O2S1=g004FS1>Q1<Q19O2Q1;Q1<g004bS1?!st$!sg$@O2S1ApB1000S1B!s/'CQ!sa&!st$Dg005?S1Eg005[S1F!sf%f1O3pB0000i202HapB0120S1GQ1DQ1E!si'!t1$H!t$%pB1!sI$Ig006?S1Jp,1S!sI&K!sW%p,1SO2S1LQ1H!s8%g0070S1M!sR-NO2!sw+!u#$OQ!vB0!s%+1!vN+PO1S1QO1S1RO1S1SO1S1TO2S1UQ1=!tz'T!vH'Q!vC&!sH$V!t<'S1W!s/'X!u['!v'%T!v',!u}'Y!u}1V!u%-!sF$Z!u%41Q!xi%[O1S1\O1S1]O1S1^O2S1_!tt-^!tt3!sH$`!tt,a!s/'b!tt1^!tt5c!tt1`!tt3dQ1Jg007MS1e!wG%0!tw$1Q1\O1!vy%fO2S1g!wa&h!sq'gO2S1i!x4+Q1MQ!sK+jO2S1k!x11l!v-%!|+&O2S1m!uj+!s;-n!uq/!s>-oO2S1p!ss'q!s/'r!ux/!sU&!u|5s!u|1o!u|3tQ!zi$PQ1@p,2HPO3S1u!uQ/!sC&O2S1v!wN,w!xQ1!~1$xO1S1yO2S1z!xA-y!xA3!sH${!sq,|!s/'}!xA1y!uC5~!uC1{!uC220!xA&jS21Q!xD$Pp,1LO2S22!ty$2O1O2S23!uG%24!sp&23O2!x=0!sH+5!}E226p,2Hhg008GS27!x2+holdO2S28Q1;!s5&!w3$S29O2S2:Q27Q28Q29Q1=f0!s1%p,2HbQ27Q!xh$!x0&p,1eO2S2;O2S2<!sD&2;!s]%!s1$p,3HbyQ!tK-byt!sZ$=!sm&yte!{3-!s%5!#3>$2>O1S2?O1S2@O1S2AO1S2B!sA%CO1S2DO2S2EO2S2F!u5$=Q2E!u5&=Q2EfAg008bS2Gg009<S2Hg009bS2I!vc$3O2O2S2JQ1=eS2KO1S2LQ1|fEQ!s3%MQ1qfI!s3&NQ1afL!s3&OQ1WfP!s3&PQ1Bg00:CS2Qg00:cS2RO1g00;OS2SQ!s3'oS2Tg00<MS2U!s8$<kS2VQ!s3&=IS2Wg00=mS2X!s;'>XS2Yg00?7S2ZQ2Zg00?WS2[g00@7S2\Q2Ug00@bS2]Q2UQ1<O2S2^g00AES2_Q!s<&3O2S2`O4g00AlS2aO7S2bg00BLQ!t9&Q2[O2S2cg00BnS2df0f2Q!vS$C`S2eg00D@S2fO2S2gg00D`S2hQ!s>$E:f0f2O2Q2fO3dg00Ef!tX%f1O3S2iO4S2ji214__ffpB2121i228__varmap!s8$2i235__wit!s5$3!x/$i247__arith!s<$4S2ki258__sat114!s;$5i26!s8'1!s8$6i27!s8&09!s8$7i28!s8'6!s8$8i29!s8'3!s8$9i2:2H4!}z$:i2;2H3!s2$;f1f0O2n20010!s#$12!s/&i2<1a!sc$<i2=2H2!sW$=i2>2H1!s2$>!sc=!s^'?2H!#3?$?i2@1H!s1$@!s]EA!u4'!uj%Ai2B!s8'2!s8$B!uL'C!s>'!vN%Ci2D!s8'5!s8$D!v0'E!s>'7!s8$Ei2F!s8'8!s8$F!vl'G!w8'!t^%G!s+$6i2H!s>'!tR%Hi2I!s8'!w+%I!s+$5Q1:Q1CQ1GQ1IQ1KQ1OQ1UQ1XQ1YQ1ZQ1_Q1bQ1cQ1dQ1hQ1lQ1mQ1rQ1sQ1tQ1uQ1wQ1zQ1}Q1~Q20Q24Q!#5H%Q!#4r/>!#Cp'7O2S2l!#5%1!#4f,!sB$!#4f/!#3S,!s_%!s1%LQ1|Q!~t$Q!~m$Q!~f$Q!~_$p-0!s%+Q2U!s%8g00FES2mQ2Rg00FeS2ng00GQS2o!sD%H:S2p!s1&cS2qQ!s%7g00IBS2r!#5]$sO1S2tO1S2uO1S2vO1S2wO1S2xO1S2yO2S2zQ!t-$Q!t%$Q2uO2S2{!s4'rO2S2|O3S2}O3g00IaS2~O2Q2QQ2RO1O3Q!#4q+JMS3!uS$!s+-g00JkS31Q2Uf7O2S32f4Q2TQ2UO1O4f2!s2-1!s^/Q!sY%8O2S33f5!sM-3!sA&6O2S34O4O4Q!#5}+KIS35!#4e+YQ2Z!s%$[Q2W!s=9!#5{%KmS36Q2UQ12O2S37Q2_Q!s7&PO2S38O4Q2aO7S39g00LPS3:Q2ZO1Q!t=9g00M2S3;!tYT!tC'5O2S3<g00MVS3=!s<'4Q2>O1S3>O2S3?!ta&!svB?Q2_g00N=S3@!s7$<!st&2?O2S3AO3S3B!sq&O7Q!uNA!t:A2^!vU$A!vJ+C!suC!v@9g00N`S3D!sB7f:O6S3E!ukB8Q3=!#:~&!z5$F!tb+G!u[E!w~W!ur&!vx%!wf$H!tA+IQ!uB:;O6O7S3J!t_~!t_$!#QQ&2S3K!td+L!td;<O6S3M!vE~!vE&!#CO&2S3N!td+O!td;=O6S3P!td-!xpA7Q3=Q!xe-QO8!s$/Q2cQ2jpB212!#;l$!#:4$3i2J4__x!#=9$Ji2K4__x!#=S$Ki2L4__x!#>:$Li2M4__x!#>T$Mi2N4__x5!s4$Ni2O4__x6!s4$Oi2P4__x7!s4$Pi2Q4__x8!s4$Qi2R4__p!t>%Ri2S4__p!t>%Si2T4__p!t>%Ti2U4__p!t>%U!#9FFQ1;f0f4O2!#H8$f6f8O2Q1;f8Q1ef6!#76$RO2!#LM&!#6l$SQ27f;Q1>f7!|J&T!sh&!sJ$!s8$Uf=!s:%3Uf?!s0+AO2Q3T!#K3-!s+D12J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$Uf0Q1;p,2FAQ1`O2S3V!s6%NFQ1VO2S3W!s6$1S!s5&XQ1>!#Mb&!#Ks%3Yp,2nxp,1L!#N1%ep,1S!sk$!t$$!#QT&;p,2Hxp,2HLp,2Hep,2HSp,3HNFp,3HFAOC!y_$!#EW%!#A3$!#AQ$!#B%$!s+$9!x3$:!s+$;!#CWB!sL$=!s+$>!sRH?!s+$!#DWC!s+$A!s+$!#D?%!s+$!u6%D!t|-E!s+$F!u<-!#C[%!s+$H!s+$!#CC%O5!vz$o!#S0&!yD$ZO2!#V=/!#T#&!sC$[!#So,7!#So'3Z!#Sd'3\!s/']!#Sd07!#Sd33^!#Sd/!sk,!#Sd%3_!#E3~!#E3,=!#D|<!#Rd4!#QQ7!#D|@fS!#Pj$3`Q3\Q2ki2V!#Gr&!w[%V!wU%!wm-!z=~!z=~!z=Ri2W!u~'!ur%W!s+$VQ3[Q3]Q3^Q!xq~!xq1n!xq>n!xq?n!xqIQ!xj$!#8L,!#H_$!#H]&!#Gr52O2S3a!#HA1!s2+!#Gk&!#D#Z3=Q37!#<\'b!#>zY!#Aa<4O6!#?x-b!#=[>!z?$J!s+$K!s+$RS3c!vI,!~|$f0O2S3d!#:w+2O2f3O2!sD&!vK$e!#:L?RS3ff0Q3X!#8x$!#8n$=p,2HSO!z<%!#8S$!}B~!}B~!}Bd!s+$!}6&O4Q1pg00ODS3gQ1k!w9$j!#8s&0!#k#&[O1S3hO1S3iO1S3jO2S3kO2S3lg00O_!#hq$!~&~!~&;i!~&>i!~&?i!~&W!~#3!}s$1O2S3m!}[C!#H`]!}r,n!}9;3O6S3oO7S3p!#HSH!~u&!#Q,$7!#NN&fO2S3qO3S3r!tB+s!~'HR!vA'!}j'!}z$t!v;%u!#?+&ef1!t3&vO2S3w!}u4R!}l-2HSO3S3x!t:$4S3y!zo%!{%-!}i~!}i~!}id!|i0!}%0!|u|A!|u>A!|u?A!|uG3\Q3`Q1B!|o4!#;I%!|j+!|<Eg00P@S3z!s7$`g00PcS3{!#~?+O3S3|!#Z<'!{=9!u+$!s1$!#8t~!#8t~!#8tsS3}O4g00QA!#88&kQ3}!#8208Q13Q!#8h$~!#JX+3j!#JX+k!#JX'4!#uI&41!#JX/3j!#JX342!#JX0k!#JX143!{j~!{j/;Q1gg00QmS44!uy%O2S45O2S46!|,=!sB$!|,;!s_%!|,I40fV!#Jy$47!#i+$!#:17!#:#Z3o!#ZTC2_Q!|g'Q3{Q1S!|]$4!#eV'49O7S4:!#[LIr!}d%RJS4;!s7$|!t+03i!t+%<O3!#d0&!#9~Pf1Q1;f0!#VW$4=O2S4>Q1;Q3vQ4!#|g-!#9q-!zf$!$/p$!#9z-4?!t6$4i2X!#L2&!|\%X!|+%!|>-!~~~!~~~!~~di2Y!v8'!s\%Y!s+$XO5O4!{r$kQ3lO2g00Rmp,2nx!#:b0~Q41Q42Q!~&3!$+4'1Q1xO1S4@O1S4AO2!#3f+!s4%!$+1,4AO2S4B!#3q+C!s/%!#3n/4A!#3n2!#3k/!se,!#3k$!#3\|!$&G+2nxO2S4D!#^_$nx!tS$O2S4E!#3c=E!#3c>E!#3cF4C!#Fa$Q47Q40fYQ2KO1!#ul'Q2!#cF7mQ2RQ2n!#tL&!#tU1!u>$FQ2|O3S4GO3Q2~O2S4H!s^4!sU%qQ2yO1S4IO2S4J!sB1vO2S4K!sq$!sn+L!sn&!s/,H!s/4L!t:=qQ4IO1S4MO1S4NO2S4O!sJ04MO2S4P!s:&4JQ2}O3!tM+!t8-!#ve&!s$1!#U<8!s+%4f4Q32!#vZ9!s8&!#vC'5O2S4Q!#vC-!#UV^!#lD'1!$@[,4RO1S4SO2S4T!#7k'UQ!#v>CTJS4V!tYU!#K4%K!#K4&!$2c-PO1S4W!$:x%4XO2S4YO3S4Z!u4$!#qf&!t-HH!t-74!$3k/3h!t8%!t<%[!s1,\O2S4]O3!#M3,!t}-2AO1S4^O2S4_O3S4`O!#wBJ!vMXBQ3=Q!t3+!sSA!vG&<!t`L!#{GW<!#\:04a!#>rG!#za&S4bO7S4c!#zg_!v4&!#?[+d!u`DC!#|$b!vx/S4e!#_#\!uPAHQ2_!uP,!x1\!#y4<9O6S4f!t#]OQ3EO7S4g!sg,!sP:b!#D{R4@O1!#Cp+7!#x`0!#xf@!#D+,!#b1$L!s+$M!s+$N!s+$O!s+$P!#DP%B012S!#:~>!#bF$6O2S4hg00TnS4i!s;$ef3Q!#4K$jf4!#bo%ef4Q4\O2!sD&^O2O2O2Q!sX%3R!sG&^O2S4k!sY/XO2f6!sQ$!#xQ$7!#ci$;f3Q1ef7f8!so%S4l!sZ&8f9O2Q1V!#xb':O2S4m!t|&!s3$nQ27Q4mQ1;f:!sP$!t+%4m!#xY&4mfA!s0&n!sL%!#?L$!#xP7!s+M!#xzN!#xt%f0Q3VQ3W!$E0+!#x,&!#x%/2nxf?p,3DNSp,3DPNp!#x3$3HPLp!#x9&Pp!#x9:i2Z!#En%2!#G0$Z!#En$!#F4$!#FF,!#I-~!#I-~!#I-a!s+$!#Hz%i2[!#I:&!t4%[!s+$Z!z`'g00UHS4og00VTS4p!#F1$1!zM%!s5+!#g`,!#<\$6!#<H$qO1S4rO2S4sO2O2g00WfS4tQ2U!sb-2!#aw$>Q4of0!{t%0Q!sW%i2\1z!vS$\f0Q1eQ1M!#Jg%@O2S4u!$Jr?!s%84!s%Cx!#>T&v!#>l+!s$ES4w!s,%xO2S4yg00XB!vI'6!uU+Q4!$Q1%4y!uW$S4z!v3$Y^g00[4S4{p,!$R=$!|$%2nxp,2Zp!{U+L!#M4%!vr%|!#M#,r!#M#'4s!#Lt+}!s/'~!#Lw0r!#Yg35!#Lz1s!#Yg151!#N{H!#MIc1J!xP-52Q4D!$Re+4u!$RZ153!$D><Q22!w'%54!#Mb<!sB$!#Mb:!s_%=Q2EfB!#Y{$55Q1|fF!s3&6Q1qfJ!s3&7Q1afM!s3&8Q1WfQ!s3&9Q3\fT!s3&:Q40fW!s3&;Q1BfZ!s3&<Q4}!#:+&!#y28a!#xn-S5=!#JA_!#lt'3NO3S5>!#B?/!#ZlH!s[%!#=g/qO1O3S5?!#Z\NK!#<o,ef0f1!#;7'!s7$1f2O2!zO3!#9p%f0!#99+3HPLO!$K@$4i2]!#8P&!tD%]!#52,Y!#5b,!#5z$!#64$!#6L$C!#8P~!#8P~!#8PZ!s+$!#8D%!s+$]p,2HxO:g00\HS5@!zS'7Q27Q3d!#_G%0Q2?O1S5AO2S5BO2S5CQ27g00\bS5D!#=Z$0O2Q5@Q2Sg00^2S5EQ3{!s]&FO1O1S5GQ5G!t$$hg00^US5HQ5GO1S5Ig00_7S5JQ!#5k$g00`7S5KQ4yO1Q2qQ2rO1O4g00a;Q5Gf0O2S5LO3S5MQ2h!$Iz$a]S5Nf0O1f1O3O2i2^2bs!wG$!#C6%S5Oi2_1k!s:$_S5P!t~&UQ5PQ5@g00bZQ3{!#Q_$5QQ!u7&BO1S5RO1S5SO2S5TQ5T!uq%cFS5U!u#$3RNGg00dNS5Vp,2fxp,1RQ5K!#:O,!$hU'4!s8-!#:@-!s2'4WO1S5W!#9g15X!s,%Y!s>3ZO1S5[!vR&eOS5\O5S5]Q!tW&f0Q5KQ2e!vA%fbp,1eQ1e!$7q&!x>%^O2S5_!t{1!to1!tM%!tJ3`!#=#3!sY$!ts5an!{`'20000O1g00g?S5bp,1M!vF$e!$>/$4!tY$cO1S5dg00hAQ2y!sC%nx!$dn,5eO2S5fO3S5gQ5\!#b`&2hQ5Sg00i>S5hf0g00j?S5iQ5Q!$$t&4Q4!x8$j!tf%kg00jbS5lO3S5mO2!tY'!$dm$44!$cR'oO2S5nO2S5oO1S5pO3!t>+Q5hf0Q!t4,1Q3>O1S5qO1S5rQ!t&%s!t&%5^O1S5t!sd=5!xk$u!s\&v!s\%21p,4have!ux/wO1S5x!sp=!y]%y!sp&z!sp$p,1eO1O3Q5EQ5QO1S5{Q!$`y&k>S5|f0Q2mQ5{Q5z!s/'!uN+!sV$}!sv$!sB34SO1S5~!sB0s!s/'v!s/'mQ2QQ5{O1S60!#_6/2g00lES61O3S62!uD,2f1O2Q5hp,1Rf1O2S63O3S64!#8g$i2`1qpB112`!~=%O2S65O2i2a2R'!~B$aO2S66f0!~A$O!#5%%!#Ma$!su$7Q1;f1!{k%68!#G&$!#4{&!sG$9Q5@Q!#4d'!#3r&Q!#3m%2O3O2!#3g+Q!t9%!t0'3O2S6:!#OS$5A!#Ne&!t,'4!#4&$!t&<5!t&2!sa-5!saB6!sa/!tc%!sa'7!saB9!sa/g00lep,1eQ5!s4%mLS6;Q1>!s:+S6<g00mlS6=!s:->O2Q6;Q6<Q6>!tM%!sM$nHS6?Q2eQ2fQ2e!tU$!#6I%Q!#6D,Q!#4i7f1Q5`Q!#3M4Q!~],65!u0&aO2i2b1b!s3$bS6@g00nfS6AQ5Ef!sZ$Ef1O1!|F'Ef2O1f1f0O3!#9@'oDS6Bf3f!xC$Bf3f1O2O3S6!#m|&!vR%6B!z`&!s/$0O2!sh%5Ef3O1!sA$3!#F6%6DQ6C!sB&4O1!t$$!sB&g00onf2!tO%f0!#>b/!s-%0i2c2b!uR%ci2d2b!$P|$di2e1n!s1$eS6EQ!uW46D!|+$c!s+$d!s+$eS6Ff0Q5R!}r$RQ5Z!~~%6GQ5[Q2G!xy$ZO2!uX+Q5RQ6G!uZ$!sV$[O2O3dO!$%j$@S6H!}d'!su,g010RS6I!s7%O2dO3Q5[O3S6JQ4tQ5SQ6G!sY$!xo;!#<0+f1!#8n$\O5S6K!y-15`O1S6L!xp'S6M!xs2!xn%Q6EQ!uj2`!uj&NQ6L!uj'`!uj3N!uj+6L!uj2O!uj1`Q5lQ!ue&`!ue%6LO3S6P!ue'N!ueJQ6G!uf-Q!uf,f!{O;!{J'Rg0115f>!$s&$6SQ6;!uE%!s9%3S6Tg011US6UQ6TO1O2S6V!sK,?!sK&WQ6UQ6WO1S6X!u#<!tg/!uR$!th6S6YO2S6Zf!|:&f@!t0&[Q6?Q2UQ1<!w=$CQ!#6aA3!#4?-S6\Q6Zi2f2Rk!{5$fi2g3Ho!s3%gi2h2H!s2%h!sY$_!#73'!v6$!#S7%!#72$S6]!#5l&!vS&^!tW?!u5&_!t[/`g011nS6ag012OS6bg013WS6c!#FB'14]S6dp,1Rg015aS6eQ2!#vX$UQ5c!s/%!$XG$!s:%1eQ1jQ4xO2S6f!sE'!#?r$!s3'bits!s@,ave!sa'<!su+nx!sT,yt!sG&p,1!sQ+gQ2Q!#Pe$!#<p%S6g!#u70S6hg016>S6iO3g017ES6jg018HS6kO4S6!|O$mg019LS6ng01:TS6oQ!$o:9!s%K4NO1S6pO1S6qO1S6rO1S6sO1S6tO1S6uO1S6vO1S6wO1S6xO1S6yO1S6zO1S6{O1S6|O1S6}O1S6~O1S70O1S71O1S72O1S73O1S74O1S75O1S76!vT$yQ!u/;!sL%7O1S78O1S79O1S7:O1S7;O1S7<O1S7=O1S7>O4S7?Q2mQ!xs$;\S7@g01<dS7Ag01=jQ7>!%7{$7BQ4!#FG$4Q!#\2%7CO3S7DQ7AQ!t`%5AO3S7EO2S7F!sz%Q6nQ!s`%2!#Lx$g01?2S7GQ1<O1O4S7H!tK+@:S7IQ61g01ABS7JQ!sL&Q!sT-K!s}&7@Q7AQ6oQ!uV%L!|8$!#E9%3S7MQ!tT%N!tT-!sJ$!tT&!sy/O!sy07>!sq2P!sq&Q!sq->!sq/!wJ%!vm%RO1S7SO4S7T!s|'!u$5!w]$UQ4X!#KJ+4S!vo%VO1S7WO3S7X!tE&Y!tE-!sZ$!xd/!t>%ZO1S7[O1S7\O4S7]!uF1\!uF&2>O1S7^O3S7_!t&&`!t&-!sM$2u!to$!sw$aO4S7b!sr'!w^&B4S7cg01BfS7d!sR$!yk$eQ7GQ5AO1O2S7fQ!sb%!}b$6b!vd%hO3S7iO3S7jO3S7kO3S7lO3S7mO3S7nO3S7oO3S7pO3S7qO3S7rO3S7sO3S7t!#6x%5c!s+$!#5A,2hQ5IQ!#T%'Q5K!#AV$yO4Q5L!#AM&!#5_%!#cl$!#7;,!s-$\S7ug01CnS7v!sm+cQ2y!#c[&nxp,3Cnx!tS%!#4S%U!t$%!#V;&3!sq'w!#bZ/4|Q4~Q50Q51!#bf}52Q!#b<<!tu,!uu&S7x!#bC<!sB$!#bC:!s_%!#bN$5Q1|Q56Q1qQ57Q1aQ58Q1WQ59Q3\Q5:Q40Q5;Q4}Q5<Q1BQ2!$=`?!#w2Ag01E8S7y!#}p+!#`9@S7z!wg+f0!wd%1!s>${f0!u|%!s\%4S7|!#\6%B!#_Z~!#_Z~!#_Z~!#_Z8g01E_S7}!#?g%!$:3$4Q5Ag01F?S7~!$5F$80O2S81O2S82O2S83g01F_S84!s^%82g01GBS85Q27Q!$8e,!sT%6O2S87!sA2!t:-!#RW$88O2S89O2S8:O2S8;g01GmS8<Q4DQ86!s+$:g01HVS8=Q4DQ4DQ2Gp-0Q4DO2O3g01I<S8>Q!#fU%;!yH$i2i1x!wP$i!s9%Q2Ug01IaS8?Q1!xd&O1i2j1y!sM$j!sS%S8@!|w,!#Hl$!z+%2Q82Q89g01J?S8AQ2!#}h4?!tH$!tC&!s19!sJ$!s%$G!t_%JeS8B!tm+KHS8CQ1?!tm&4O2i2k1m!sc$!#am$eS8DQ13Q13!#JY%13O2S8EQ81Q88Q!tg844!tgE!sJ$!tg+Q!tb'Q8CQ44!t],!tX1F!x3%!#L3&!x<$GQ80!y^%KlS8Hg01LQS8I!t\,7~Q7~!tT:8I!sr&7~f0O1!t>&iS8JQ2yQ5AQ8GO<S8KOBOBS8LO<O6S8M!#7U~!#7U9!#un$!zy%N!#un+88!#I]'89O!#un&8O!s/'P!#un/88!#un38Q!#un/!sk,!#un%8R!#8x@8;!#8f<!sB$!#8f:!s_%!#8f&8OQ2MQ1|Q2NQ1qQ58Q1aQ2PQ1WQ5:Q3\Q5;Q40Q5<Q4}f]!#sX$8S!$OX,!s%/!$@s1{!$@|0tO2S8T!$At-!sX34K!sX1sO2S8U!$CA$8V!s[+!$@y&S8WO3S8X!$@s>1Q2Uf4O2S8Yf2Q4QO4!%82/!$@}25!sX&!|y$ZO4O4S8[!#ueB!$@3CQ!$9\D!$9/D!$88^!$7$97O6S8\O7S8]!$6Bq5RO3S8^!$6@3S8_!$69_R!z56!#d3$!xR$`!#T6$!#_-$S8a!#eL$1ef3f4O2O2S8b!$5K+f5O2S8c!$TA$8d!sn&!s;$e!sn$;!s6+ff9!#dH$8eQ1;f5!$,m+2BO1S8gO2S8h!$4iG!$4KBRS8i!$hE%!$496nxf@!$3{1!$3v$O;S8!vr%4i2l!#zC&!#zU$l!#>I$!#>[,Y!#?,,!#??$!$3s-!#Am~!#Am~!#Ammi2m!vb'!z\%m!s+$lO4O3O6O8Q1eQ5c!#Zo$8kg01M0S8lQ5cO1S8mO6!#LfAQ1eg01MQS8nQ6lQ76O2S8o!su&pO1S8q!#M,9Q!sX&>O2S8r!#M6-eQ!#[W'!sH$?O4eS8sQ6aQ6bQ6mQ7FQ7s!#N[/!$?/&Q4uQ7CO2S8t!$5@$>!uV&!#>$$uQ4y!{C%012\S8vg01NUS8w!$2p,NFQ8g!#B&$5cQ8up,3AmP!s+$N!#M|~!#M|W7!#mr$P!#Cw%S8x!#F4'22O2S8yO2S8z!#<P=z!#<P>z!#N8_!s%%!$0x<8ZO4S8{!$x1v!%@[%!%A['8|!sVBNQ2_!$1h,KO3S8}!#8D'S8~!#9N'8~!#8GN!v#-7Q1>!$13&!#7t%0f!#w,&9!#u]%!$1C$S91Q1;f2!$1T$3O2S92!#7;/!#6{1!$1\&!%=#$P!$,u$4S9!$1c%S9!#kP$!#P~~!#P~~!#P~~!#P~;!~J~!~JX1>!#4K$5cO2S95!~1=!sB$!~1;!s_%!#YC~!#YC8!%%M/4_O3S96!#YLGQ2U!|F$!|=$!$-k$97!{p$12Jf0!v2$!#YN'9!x~%!{N~!{N~!{N~!{N?S99!{Q~!{QZQ8u!$4O'8g!#5x$:!{Y>:!{Y?:!{Y~!{Y=!{S$96!$cm%5AO2S9;O3S9<!%2A58gO2S9=!$ZI'!{zGQ1eQ97!t$&!$C`$!vJ&!|':!$vm$!|'~!|'~!|'~!|'A@O<Q8kQ8mO6!#E<+!#F9%BO2S9A!#EG$9BQ8p!#EH'8o!w^&C!wl$A!#z@$9DO2!#F]4FO4eS9E!#F],HQ7rf0!#HHB9DO1S9F!#rn&!#H2>!#s{%2S9GO3S9H!#H:<H!t[$I!t[-KQ7q!#`G&<O2S9J!t1&9GQ9GO3!sh3K!sh$K!sh-NQ7p!#H|86f!$<N,9L!#I%&!~[$!sC$!t?$M!#I%,9N!sp&6f!sp,9LQ5c!sa'f0O2S9O!sX,P!#p&~!#p&[!$$H%!yR%QQ9LO3S9R!#59=R!#59>R!#59~!#59@!#4r'7CO2O3S9SQ7y!sB'!sH1!{k%TO3S9U!$sT,!xm&VO3S9W!#5WK!vd'f0!tH$!vn$ef0!t3&X!t$,!#q>&f0Q1j!#5d+!~R%!#5dh1!#5dM1!#5dM1!#G9~!#G9U9RQ!$b:$9Q!}4+f0!}3-Q6f!}c/ZQ8wp,1SQ4\!#=b&Q1g!#S^,S!#S^~!#S^dS!&7^$9[!%9]$!&2}$SQ4\O2S9\!#?}$]!}j>]!}j?]!}jz!#S6]!%J}'9^!sVBr!#S6/4]O3S9_!$va+!}tE7!#IL,1fO2S9`O2S9aQ1;Q9`!~%&!w-$b!#@a01S!}z,c!zV%!zh-!}z~!}z~!}z~!}z3S9dQ99Q9@O<Q9Lf0O!st%@Q9MQ8lQ6fO1S9eO6!#A';LO2S9!#=N/g!#A0'!#@}%!#=O&h!#@}6NO4eS9i!#>^,OQ7o!#=l/!$09F!#A'/S9jQ!$>h-!#4-&kg01P0S9l!sd&!}t&Q1gp,2ZS!#Lf~!#LfWL!#3R<!sB$!#3R:!s_%!#3RV!%F-\!%Wx+3b!%D2HS9m!t=&3uQ67!#]c3RS9nQ!%VW'9o!zo%!{%-!#]J~!#]J~!#]J~!#]J~!#]Jd!$v-$\O2S9p!#;n=p!#;n>p!#;n\!%W^cQ4]!#EgA!tn$!s1$4S9q!wM%!w_-!zq~!zq~!zq~!zq4!ze/!${G~!${G+!#\jB9\!$zu$9r!zq>r!zq?r!zqS1B!$,p$!#75[!%U6J9_Q3=Q!$y5P!$$:&4>!$#X%1!%6X$!$y$7RQ!%TE&S9s!xQ%!xc-!{u~!{u~!{u~!{u49dO:Q9MQ9e!#|jD9hO1S9t!#[H2!#Z~>OO4eS9u!#B\,QQ7n!#Z<55ef!#Z+-!$@X%<O2S9v!#OI-w!$J~1!sd'!#O{$!#Y~-x!%8x$!sH&22!#PE'!$t8'XO2S9yp,1P!#Mq$z!#:n~!#:nE!&8=>!%R80!%S{;wO2S9{!%RF,r!#GZ$|O3S9}!$7p3!%Q_?8Yf3Q34!%Q_0S9~!$7c36!s6&4Qf6!sP,!%QjF!%PN]!%R%$QO2S:0Q4TO3S:1!#i`,N!#rT$:2!#<>'!szFNQ4YO3S:3Q3=Q:0!#|~+:4!$8RY!tD@:0!%M_/!$87F:1!tc-5!%L@b2_Q!%UI+:6!uZw!%MN%!&JP':7!$;[:8O6S:8!%K]\IQ4fO7S:9!$=gC!%L#+!z>^7Q9VO3S::!yB$!y}O:2Q9;O3S:;!xm0O7S:<!%LXo!%LR&B012T!#3d>!#5y$8c!#<[%^O2S:=!%6n+!#6$$:>!$=b%:?!#YE%5!$,3/5!%L6$O2Q3UQ27Q4h!$=S&!$=g$6O2S:@f;!s:%:@f=!%M6'1ef6!#U8+Q1ef7!tT&A!#oI':!$R'$!t3%!$>+C!#>c0!%KW@!&EG/f0Q3WQ3XQ2;!$>@+!$>O&!%KZ'nxfFp!&DV/bp!%KC+O!#?x%!s+$!%7[~!%7[@B!#Y^$vQ8l!$Zm%!#Y]7r!#YR,:B!#YR18r!#<s$:C!#YR6QO4eS:D!#=t,TQ7m!#=81!#?;-9j!$bI1!&m-$!$bK4:EQ!$bF'!sp&!#:k$!sY&!s,+3Cby!t?'!$os%!$bS'!s6$!$bU,:F!$bU~!$bU]!uI/O3S:G!#J#<!sB$!#J#:!s_%!#QrW7zQ!$a-$!tS%!#cy&:H!yc-!#Gz~!#Gz~!#Gz~!#Gz67}!%8d'!$_q,7~!#Bo'1S:IO2S:JO2S:KO2S:LQ8!%9A':KQ!$`}$!&v'/!sN%MO2S:N!sC4!t6/!~+-OO2S:PO2S:QO2S:RQ8<Q2=Q:M!s+$QQ8=!yD$=!$`|%2=O2O3Q!$`w2!w:$iQ1;Q8@!zj1!$`L&!yJ%2Q:KQ:PQ!$`I^!$_a'8EQ:JQ:O!$_V_!$^}'8GQ:I!v8'Q8HQ!$^mKJ!$tn'!sd'!$$&%!w+,SO<OBOBO<O6S:T!#3i~!#3i-8Q13Q!xP%!'/j,:OO!$^]&:P!#;n&S:V!s/'W!$^]/:O!$^]3:X!$^]/!sk,pB1!sF$Y!#54L:!$#F=:!$#F>:!$#F22MQ:V!$^iFQ!$^b5!$IH8!$IN&3!#LJ,:Z!&nb1!%w4+8ZO4S:[!sU/O4S:\!%Sy`7Q!&}<'2DO!#Ds&S:]!#G'Cb!#Irb!%x]'5jO2S:!$[y&S:_!$^,s5O6S:`O7S:a!$^,rF!%mD/S:b!#GaW!$]t01;f0!wU$S:cQ67Q!$]t%;!$^+&:df6!$]+%`Q1;f4!#6}%!%3=$!#Es?!#Eg6RS:e!$\g1S!#@J&:f;!$\e$SO8S:!'%v$!#E,$!$\I~!$\I~!$\I~!$\IA!s+$!$\=2!#GE1!#^@A:CO1S:g!$:bFSO2!$[k>TO4eS:h!$:W0lQ!$:#/YQ7k!$:#7!%8`$7WO2S:i!#^v2FA!#Nn%j!#^v,:kp,3DNF!$9x&y!sO$!#^N,FA!%04+11Q1]!%TI':lO2S:mQ5c!#Od$n!#Gk~!#GkDQ!#7|8!%d'D!#UBV!#[P$!&$y+:o!#UrI!#7z$:lO2O3S:p!#Uz/O7S:q!#W%h!$:h%W!t5%r!#W1M!#V{%!$/x'YO3S:s!tp-t!%f%O!ym%:>f0O2S:!&TX$ef0!ux$S:vQ:=!yS%w!#UH+1!{#&xQ1ef2!#UF%y!#UF+y!$Ei$:zQ:>O!$\;7!$JP%!z|$fF!%fi&!s+$!#S|~!#S|F!$-L:UO2S:{!up&|!#Ss1:{!}p&}!#Ss6YO4eS:~!~~-]Q7j!#S,+Q:jQ2yQ1gQ1gp,3C32!%Gp&g!wk$!$?f$g!#Rn,;0!$EA~!$EA]gQ1gO3S;1!#Dn<!sB$!#Dn:!s_%!$E6~!$E67rQ7y!$:3+!$DAJ9`Q9`!$C{+!$9$/;2!yl-!#T,~!#T,~!#T,~!#T,8Q1g!%57$;3Q84!s4%!#SZ%1i!$AR%!sF%4O2S;!s?29O2S;6O2S;7Q8<Q1iQ;4!s+$6Q8=!sN$i!#S7%1i!#S7C!{3%!#PC&g!%4S&Q!%0%%;8!}9~!}9;8NQ8PQ8QQ!%-jB;7!}7>7!}7?7f!%-jY!#O#$!}=B!#K_QnQ49O7S;9!#KDCs!~@D2_Q!%&=/!$DiG3tQ4=O2S;!vz$3wQ!&V?$!%$H1!~]+!#Ig$!so%4S;;!s/$!#Ign!$Dj~!$Dj~!$DjQ!s+$!#Ig2!#IXB}O1S;<!$~CA\O2S;=!#IV>]O4eS;>!#=D,`Q7i!$\E81gQ7^O2S;?!#IB/Q1g!#kC$;@!#I@,;A!#=m/!sk%;?!$%63;B!&;6$!#Ih,1S!#?T%\!#IC&;C!#IC~!#IC~!#IC8!#HnB!$3U$!#HX-;D!#HXfr!#HX&!x5$EO3S;F!#H[Tr!te-G!#HMR!#HC$9b!#H9&;H!yw,3v!th&IQ!#H0&:zQ3v!#G}A1S!#G|~!#G|U;@Q8lQ1gO1S;J!#t{6;=!u_&K!#H%1;=!|Y&L!#H%6`!}c$M!}c-bQ7h!|v0!$OJFu!%X]81!#u76;N!#I0,1gQ2u!'?9%ep,4C100!#u'&1!#u$-1!#t}-;O!#t}~!#t}]!u>%O3S;P!#>~=P!#>~>P!#twd1!#tt+;Q!y]-!#tt~!#tt~!#tt~!#tt:1!#tq4uO1S;RO2S;SO2S;TO2S;UQ84!sS$;T!#H5&>!&oi$eO2S;!'H<$!sE$O2S;WO2S;XQ27Q!s@,!t40!}x$YO2S;ZO2S;[O2S;\Q8<Q;VQ;W!s+$[Q8=!s/$V!#HY%;V!#tjE!zW%!#td&1eO2Q;TQ;Z!#tak;SQ;Y!#tak;RQ7^!#t\RuQ7^!%TQ&^O2!#tJ,;]!#tJ~!#tJ3!x0%^!#tJ+;Y!#tJ';!'I4+;_!s/'`!#tJ/;Y!#tJ3;a!#tJ/;!'I42;b!#4YL;\!#4I=\!#4I>\!#tJ4;_!#LI~!#LI=!#@{@V!#cC0;cQ3Q!$;f-!&_\j2A!&_\1!$jnI!#|3&f0O2S;d!$k$%7O2S;e!#po$!&6>&!~}&^O2!#MH7ep,2He!#MH+!#p7$!#p1~!#p1~!#p1~!#p1V;@Q;J!#p&D;LO1S;g!#A=9!#MP&aO2S;h!#MP>bO4eS;!$k7-!%u8'f8Q1>Q;h!ss'fO2S;j!si5gO4eg01QES;k!sk%O2S;lO6!s$=g01QfS;m!sm-!%w9%?Q7tO3O4S;neQ;ng01RmS;o!tk&!sK&g!s/'!%wp'!%xC&!%xv+Y!%zI3!%z['!%{;&!%{k+N!sS4!%}W%Q!%~1'7?!v6'O3O3S;p!&'$0!&'0';qO3S;rf0O4Q!uW0;rO4S;seQ;sQ3gQ!&AL&!&Jx$!&Bt'RO1S;tQ5lO3O2S;uQ5d!&DB0!sV24!%|T&;v!s[+wQ5KQ4xO1O3S;x!sc=3>O1S;y!s^+zQ5K!#tX$!s`${!s`5!xH$|!sM$!+,w$!sO$}!sO5sO2S;~!sO%bits!sO$<0!sO5vO2S<1!sx&ave!sO%2!u'=5jO1S<3!u''<4Q5KQ6f!s^%5Q1EO2S<6O2S<7O2S<8O2S<9O2S<:O2p,3H23Q3gQ;xQ<:!s5$4!s5${Q<9p,2H9!s4$}Q<8!sC$6Q3gQ<0Q<7p,3H18!s5$2Q<6!sD$1!s5$5Q1E!sD$!tb$4!s$/S<;!u?,;uQ5KQ8oO1!x?/!ws%!%6H'4xO1S<<O2!sL2zQ5KQ:{!s<2|!sb,6oQ79O1S<=!sb4~!t0-e!sD3!wB$!sj-;O1S<>!sL4!w+$9!w+$!w%$!s$/S<?eQ<?eg01T;S<@Q6l!wy$2mg01UCS<A!%r'$UcS<BO2S<Cg01VkS<DQ2UQ<BQ;tQ76O4Q2mQ<CQ!s=,vQ<<!s=6yQ7U!s=55kQ<=!s=6rQ7e!s=6uQ<>!s=5<3Q7LO4Q2QQ<CO!'+V1S<EO3S<FeS<GQ<F!}{$!&:-&5cO2S<HQ1;Q5c!#</%7WO2S<IO2S<JO2S<K!vn$!#H|'2FAO2S<LQ3VO2S<M!sD/Q6fO2S<NQ1;Q6f!$h?$<OO2S<P!sM&!+7~/3ZO2S<QO2S<R!sm'!+7h,!#=|$<SO2S<T!tS1!}&%2S<U!su&aveQ1{O2S<!td$W!sU&!%zO-!s?$XO2S<Y!sD$!#C5$!#J~/0Q2@O1S<!tf$[O2S<\!tF'!#lg&!uJ%]O2S<^!}l&_O2S<`O2S<aO2S<bO2S<!vv$dO2S<!tu$!v5$g!}-$HQ<J!#TA~!#TAV<H!#Ff<!sB$!#Ff:!s_%!#T1V!$}:f!$9tE!%SW'S<h!$m-O!'U_':=O2S<i!#^@3Rf0Q3W!#^C%3HN!#^C'S<j!#A^,!#VG~!#VG~!#VG~!#VG5S<k!#Ox%!#4,$l!#Ox+7W!#Ox'<I!#Ox'<m!s/'n!#Ox/7W!#Ox3<o!#Ox/!sk,!#Ox%<p!}F~!}FYJ!}F>J!}F?J!#^Q[8SQ<m!$wQ~!$wQ$6!#O~27V!#O~-!$waR;Q:=!x@3!'M:32NFO2!}`0S<!%$d$4S<r!s/$!#Om:!}i~!}i~!}i~!}i,!s+$!#Om'S<sQ3gQ<MQ<f!s/$LQ3V!|f~!|fY!%9B=<!%9B><!%9B[Q9mQ9nf0Q3V!'3,%3HFAO3S<!+Jf$4S<u!vn-!#hF~!#hF~!#hF~!#hF6!yoT!y]/!y{5!yoc3V!yo=!sB$!yo;!s_%!yo8WfN!&6P$<v!y|$!#A~r!#`g9!'_BT]!#7g,S<wO7S<x!#8\'<w!'^JZ`!#Nc$y!#`k%`!#82AFAO2!|p2z!t5$4S<{!yL%!y^-!|p/!z<%!|p~!|p~!|p|O4S<|Q3gQ<PQ<e!s/$NQ<!#yC~!#yCW<N!#7x=N!#7x>N!#L$~!#L$8!#ji;3oO7S<}!#LGOU!}$+!&&ZHRS=!$}/'7Q3df1O2S=1!#G;%!$|p$xO2S=2O2S=3!|z5S=4f0Q3lQ1jfz!$'x/!#:Yh!%af~!%af~!%afR!|P~!|PXO!|P>O!|P?O!|P~!|PQ!#:RG4!'\_+S=5!#KuIUQ2_!%DH+S=6!|zK7!#:o33kO!|i$8Q1;Q=!%DX:S=9f0Q1k!|t~!|t~!|t~!|tQO4S=:Q3gQ<RQ<dQ3gQ28Q<Q!$4z~!$4zW8!}3=!sB$!}3;!s_%!#KWW3cQ!+>p0holdfDp!+>p-S=!$J-$!#K[~!#K[~!#K[~!#K[<!yO0!z#F!#8$~29Q<Q!#8$=Q!#8$>Q!ysG40!ys$}!%TY+!+J#/!s%%!%J#08TQ!&ZH6=<!${~:4!%I\&Z!+kv-S==!+ko3!$|3&4Q8YO4S=>!sW/O!%IZC!$z/D!#M+F6Q2UQ4WO2S=!+j5'!s}_=?Q!'Qa116!vP%@!t,J!$|5S6O6S=AO7S=B!#;iH!uq%!t_+!&Zh%=C!%DIY!&Zb3!'?b$1!+M'%f4Q3!'`t%:df!+ZH$!s:&!#<:'!s+5!${X6M!#<^&D!${^-Q1o!#5l-?fCf|!#5p$!#3Q$!&Ij~!&Ij~!&Ij~!&IjAO4S=EQ3gQ<TQ<cQ3gQ1nQ<!%sn~!%snX!+Xye!#<ycbitsf?!#<y1!wV%!#sU~!#sU~!#sU~!#sU<=G!#M~~!#M~WS!#<|=S!#<|>S!#M~]!#6L/!#<V3!%9A,8Z!%9+1=H!#NLC9!#9tY:`Q3GO7S=I!sgC!#9{P!+vf'!#9y$J!%6aUB!'|^61;!&\C$S=KQ27f4Q1>f!+mO$O2S=L!x6$;!'S2&=Mf6O2S=N!'S9$17!#:80S=O!#:5?!'yi,XQ3Yp!+ra'!~z%>p!+rM'O!|N%4S=P!{[%!{m-!#:3~!#:3~!#:3~!#:31Q3gQ<WQ<b!s/$UQ<!#t\~!#t\XU!#38=U!#38>U!#t\c<V!$5l%p,3Hhv!$-Z'=!$]{~!$]{~!$]{~!$]{B!yn~!ynX!#t[=<!#t[><V!#a$~!#a$t!#MO/x!#tT-=R!#MQ,=R!#tQZ{O2S=SO!%h,&{!#tQ@!$?[%!|g:T!yC%!yU-!#7k~!#7k~!#7k~!#7k6YQ<aQ3gQ4DQ<X!|{~!|{X4D!|{=!sB$!|{;!s_%!#C}f!#D$6!#Y162Q8YO4!,FW/1!#YT4Z!%{yGU!#DIY4aQ=A!+K&E!'4]C!'3{-!%Sv%S=U!#W;[B!+A~96!xY$8af5O2!%T2%:df8O2S=VQ8`!#W:X!#D1$S=W!#D4$8y!%S{+!'1`,?p!%r:&!'1Z%:S=!|3%!#WK~!#WK~!#WK~!#WKAS=Y!#3@T!#3:-!#3L$!#==oX!#===X!#==>X!#3@=<v!#3@P!#3C0!'@=f!~X:8\Q4bO7S=Z!~[Dd!#c|\:8O7S=[!sg+49!~z'\!&$Z_!+N$?!~v$f6Q8bO2S=]Q8d!#3-%9O2S=^!%`,%V!#cIYN!#3;0_!#3;%xp!'=y:!#3?&!'=y&SO;S=`!ua$!#3@@!$5?~!$5?~!$5?~!#?k%2FQ<`!s/$!#aJ$!#y]~!#y]U!,CP=2!,CP>2=!#Ihb!s%%!#In1!%nPD!%mQD!#qhD!%l7-bO8S=a!%k<c3d!#>0%=Mf5O2S=bQ6:!}fLRS=c!%jc<!#fu%7S=d!t`$!'8m~!'8m~!'8m~!'8m~!'8mu2!+t~=2!+t~>2E!}-~!}-?!%w{D!}-P:]O8S=e!}-d:cQ6:Q=b!#e&$2DO2S=f!}-Og!}-;9!}--!,w&%!yb%!yt-!#T7~!#T7~!#T7~!#T76\Q<_Q3gQ;VQ<[!}B~!}BX;!#^4=;!#^4>;!#^4~!#^4O;cQ3o!,PM1!#]OOQ;d!+=@$7!#]>8!+@a$17O2!%4^+!#]7'i!xZ%!xl-!#fx~!#fx~!#fx~!#fx~!#fxd[!#Pa=[!#Pa>[!#fx~!#fxQ!%>^/!#g,E!%XD$<Z!&4%'!#fmT;e!#fc&<Z!#fc9!#wR&!|B0!$wp~!$wp~!$wp~!$wpA!#9B%^Q1EQ3gQ1iQ<!&w%~!&w%X!,YAe!$2JS!,U&$!#`d~!#`d~!#`d~!#`d=k!yE0!y]/!#7%~!#7%>!':9=<!':9><!':9S!&uV~!&uV/!%sx$!&uV\!,K/$!&uOA=!$|Q~!$|Q~!$|Q~!$|QAO4!%B:/S=m!s3,!yp$!%:o%g01WKS=!%@z$5O2S=o!%/Z$=oQ<IO!+__%!sT'Q!sO&7O2S=p!sO&p!$q#%!sO78O2S=q!sO&q!,$s%!sO79O2S=!+}j%=rQ3Z!sO;:O2S=s!sO&!%=?$!sO9;O2S=t!sO&tQ1{!sO;=O2S=u!sO&u!,2o,!sO3RO2S=v!sO&v!&L@$!sO8ZO2S=w!sO&w!#?f$!sO8[O2S=x!sO&x!v='!%D]2!s$%S=yeQ=yeg01XOS=z!%Oi%<A!%_e$O2S={Q<D!%_s%75Q<IO4S=|Q2mQ!s@07Q1`O4S=}!s@48Q4sO4S=~!s@49Q3ZO4S>0!s@4:Q17O4S>1!s@4;Q1{O4S>2!s@4=Q1VO4!s=4RQ2DO4S>3!s@4ZQ<!tM$!sZ5[!u%$Q2QQ={O1S>5!%ER'>6!%Ea/>7O2S>8eQ>8Q5lQ1EeQ1EeS>9g01YXS>:Q6lQ>5O2S>;eS><Q>;Q3gg01ZaS>=!%QL,<Dg01[iS>>Q2eQ7EQ61O4S>?O4S>@Q27Q!sT2Q!sO&D!sO&AO4S>B!sO>M!sO&CO4S>D!sO>P!sO&EO4S>F!sO>X!sO&GO4S>H!sO>_!sO&IO4S>J!sO>EQ2fO4S>KO4S>L!%Ed$>MO2S>NO2S>OO2S>PO2S>QO2!&#;/!+|@%>Q8uQ8hO2S>RO2S>!&q{$\S>TQ!%F$$>RQ<k!#D'~!#D'-!+<9$gO2S>!&\Z,8g!%><'8h!%><'>!&\Z&>!&\Z08g!%><3>!&\Z0!sk/YpB1!sI$Z!#>~L>!&\]=>!&\]>>!&\]5>!&\]U!%=1|<Q3=!&3~+S>[!#?/S!&Gz$=Q5AO2!yo&\!#?:5!%<k'>!#?4$!%eZ~!%eZ~!%eZ~!%eZMS>^O4!&$u'!#:|'!&$j,!&8R$S>_eg01\oS>`Q6lQ7EO2eQ2ep-0g01^4S>a!#3`%>?O3S>bg01^QS>!%dd,g01_US>d!sN0eO4Q!sx%>eO2!+ur,101eQ>@eQ3gQ>BQ>QQ3g!tk&4yO2S>fQ1>Q8t!yA&g!#Pu~!#PuV>f!~J>f!~J?f!#ZM~!#ZMN!~PAT!%,`/!#cc0!%,mK>h!#cf+1>Q4xQ9XO!+z0$!%,]7>if0Q4zQ4u!%,]~!%,]~!%,]~!%,]~!%,]U>UQ>WQ>XQ!#;jOg!|F>g!|F?g!#;j~!#;j=!#cs<=6!#csJ9S!#<-/!|LKj!#cn-1;Q9X!#KH'!&]X&C!#<<%!|[7kf0!}+&!#6Q$lQ4uf}!|f0!&IK~!&IK~!&IK~!&IKO!#<B+9D!#<B%B!#<B%e!#;@%7D!#<:'Q!#<5+AO3S>mQ!#<0-Q!#<'+!sD$n!#<'+n!#<'5B!#<'$DQ>P!'g4/!#I8'9L!#<+%o!%{s%\S>pQ!%C5$>o!#og~!#ogW!%C5~!%C58Q=0Q!%@H,|!#9i~!#9i~!#9i~!#9i~!#9i~!#9i,o!#9i=o!#9i>o!#9i~!#9i=!%?iKW!#9MWq!tg&=8!#NU%=!/1/,!#9D;rf!%?b%p+01@!#9<~!#9<~!#9<~!#9<]!']W&!#9D+h!#9D%g!#9D2M!#9D6CO3S>s!#9D:!sD$t!#9D+t!#9D5D!#9D$FQ>O!'F~1!#9F'5e!#9F%u!#9F+v!$`+%>uQ!$SmV!~d~!~d3u!~d>u!~d?u!~ddp!$=O/!$T#v!$S`f!$SA,!#3|?!'V0$!#3|,O8O8S>w!$Sk~Q!$Sa$=^!#Fx%4!#4_:!s+5!$>t6!$Sd6>x!$SdC!+j_2SO;S>!#~:$!'5'~!'5'~!'5'~!'5'U!'4}2!#5f':C!#5f$:!#H+3P!#5f6EO3S>z!#5f:!sD${!#5f+{!#5f5F!#5f$HQ>N!#]1+:jO2S>|!tW$i!#5c%}!#]1~!#]1W|!#5@=|!#5@>|!#]1~!#]18!&1$O!'2>+!#hLN!&0}+>!$$U7!%vl'>~!zQ-!$$U~!$$U~!$$U~!$$U5!#>1~!#>1c}!{o>}!{o?}!#Io~!#Io=!%us,!#<q@r!#IoU!td&<yQ1>Q:x!#I_9Q!%uq'?!yw%!#:r~!#:r~!#:r~!#:rP!#:c+}!#:c%|!#:c2X!#:c6GO3S?1!#:c:!sD$2!#:c'?2!#:c5H!#:c$JQ>M!'<:0!#II&;?!#:d$?!&X^&\S?4!$Bz%?3Q=k!~>~!~>d?3!~>=!sB$!~>;!s_%!#|^~!#|^a!&}S$!~>Y!#|[$;I!~>;!$<d'?!{8%!~>~!~>~!~>~!~>T!&b~&!~F+;L!~F%;K!~F3_!~F7IO3S?6!~F;!sD$7!~F,7!~F6J!~F%LQ1E!$1C2>S!tf,5AO2S?8Q2!,{W$1`2S?9!tC'5Kf0O1g01a2Q21Q5AQ1<O2O1S?:O4Q2fO3O!'1{+?;Q!&UB$<HQ>RO2S?!}2$!t&'Q!s}-d!'49$2fO3S?=O2S?>!#3[~!#3[c<!#3[=<!#3[><!#3[`!#3XX!'>RD<hQ>[!&o{H!'=u$<iQ>\!#3A0!'0`'3HNFO!s^%4S?!#3P$!#a4~!#a4~!#a4~!#a4MQ3gQ?8Q?=!#PV~!#PVV?!%yw=?!%yw>?!%yw\!{g3!+PPR3=Q9;!$-2&!{V:!tn$!s1$4S?@!wW-!#OY~!#OY~!#OY~!#OY5g01aRS?A!#80'cQ2yQ<kQ>^Q85g01baS?B!'ym'2yO2S?!0'Y$!'yx%!#9~$DQ8>!$I\%?BQ7~Q1>g01c;!'zO3:S!,Z9-?!%0Q~!%0QW?!%I>=?!%I>>?D!|7~!|7>!'&w$!|7FD!|7,!y[%!|7~!|7~!|7~!|7?S?GO4Q5!#B_&5c!-0=$f0O2S?H!$KB$?HQ!,L_$8!s<$IO2O2S?Jp,2WNf1g01c]!se31O2S?KO2S?L!sh$KQ?IO2S?M!$W%$!s<+8u!ss%NQ8<Q?LQ?M!sB,!tB%!'6x,5AO1S?OO2S?PO2Q8?Q?LO1!'[`@?KQ?K!'7Q%?KO2Q?IQ?!+/e:e!':&Ee!sV'!,gG31e!xY%!,gG2Q5c!u?$!,gD$cO2Q80Q?OQ8K!'9&$f0O4S?QQ?!+{9~!+{9\!xC,!x0$R!y&&RQ9yO2O2!#3]<!sd2NO2S?!%\[$Q?S!sd,!#4#:!se2SO2S?!093%?T!tK-!#4IX!x2%!#4O1!'RqD!$E=W6Q!,PF/?U!$iEANQ2_Q9!-xn6!tL9!swI!'t#,!#u\HS?V!vF'!wQ$97!+Ji+9>O!$b+%1>Q:=f2!s?%2!'sM;S?Wf0!x9&_!&h\%f]!$4;~!$4;~!$4;~!$4;Hi2n3Hx!x&%nO2i2o3Hx!#4S$o!#4Y$O8O4!$Rv0>_Q!#R^88qQ!#SG/e!#U>07EO4!#Uh4KO3S?X!#Uh:!sD$Y!#Uh+Y!#Uh5Le!'0I3g01dDS?Z!sz-!$h,$!s}$O2S?[Q>?Q2mQ?[Q>A!s/'C!s/'E!s/'G!s/'I!s/'KQ2QQ?[!'+M3?\O4S?]eS?^Q?]Q6aQ<A!s%$BQ2UO2S?_Q8IO2S?`Q?`Q<AQ!s7$p-0f0!sM+p-0f1g01eMS?a!-B?%<DQ5SQ8I!,cW$!'0z$f1O!-K%$1f!,zu%p1s!yy$12j!#>Y$12p12_!s:&<!s:'j12e!xE$<S?bQ<D!tS%Q<D!tN%!-9i$O4Q2yO4S?c!uj$`Q!s/+!sW6BQ4xO4!+03+S?d!sS=L!t+&!sS,e!sS=>!sS4f!sS=UQ4X!u-+g!sN=\!s{&uO4S?h!x9$`O1S?iO3S?jO3S?kO3S?lO3S?mO3S?nO3S?o!#\X/!wa7f0!#Iu$4!#[}+pg01fRS?q!-IQ&cQ5A!#J`%80p,2Rn!#><&0O2S?rQ?G!#=P~!#=P_!,<5,!#BJ&s!#J$=s!#J$>s!#<]_!#[}=!#<C[!,[6,!$fYD!#<@-!#\UC!#;9&Q97!$:C%>!#;;%!#\\/!'^<'?!#}7$!#:b~!#:b~!#:b~!#:b;O:!#:<'!}Q5!,rB%O2S?ueQ!s&&S?vQ6aQ?`Q?bQ?cQ?nQ!s80dQ?mQ!}o+1eQ1v!&fT$?wQ1eQ21Q25Q1vO!0NC-?xQ4y!#T~':Ip,4Rpsh!~A&:IO2S?y!%7h~!%7hW!#WO+!u@-!,qJ=?!,qJ>?z!#U:~!#U:CV!#U:Cz!#U:+!&tz@!#U:~!#U:~!#U:~]S?|g01g]S?}!0Y;+?~Q6!+9g'!-Zv%@0O1S@1Q!'my&PQ1eQ!/^@$!|C$7!sf-@2O!-d+'S@3g01h>S@4!sG-5Q1AQ!#r6'@!#JA$Q@2!sE$!#JB&S@6g01heS@7!sa-8Q1;!td&2S@!#:m$!s7$!sl%>!sl$<!sl/:g01iLS@;!sl-<Q@!-fc&1v!uX$!sT'=g01j2S@>!sT-?!sT,@2p,1P!sU,@Q1v!s>%Q2UQ?!-Cu&!s]$AQ!vO,!s<$!vP'4u!vP&!sR,B!vQ/CQ@4!sC/D!vM1BO2S@E!vP$B!vP2FQ@7!s`/GQ!vA0B!vA&B!vA2HQ@;!s]/I!ug,4u!v=0JQ@>!sP/K!v9-!/57%!sR+LQ4u!s?%!v:%!0]I'@M!v8+!s:$!v6'25!v6$!sN,N!v4/OQ@4!sA,P!v21N!yY&N!v/2QQ@7!s[,R!v,1N!v,&N!v,2SQ@;!s[,T!uY,25!v'0UQ@>!sN,V!v%-NQ23!sN,WQ25!s='!v#$!0ea&@X!v#,1g!|a-j!v#%!sN+Y!v#/ZQ@4!sA,[!v#1!'lS%@Y!v#2\Q@7!s[,]!v#1Y!v#&Y!v#2^Q@;!s[,_!|C-j!v#0`Q@>!sN,a!v#-YQ1g!sN,bQ1j!s=&!|<&!0mk&@c!|;-1S!v%-N!#3d&!sP'd!v&/e!|9$!sB+f!v'1d!v'&d!v'2g!|5$!s\+h!v+1d!v+&d!v+2i!|4$!s\+j!v,-N!v,0k!|3$!sO+l!v--dp,1S!sP,mQ1!y&$@d!#3+$!#Hz71efO!#@:$@nQ1efH!s3&oO2S@p!sH%Q@o!#?w$@q!s4$n!#@c$fAfO!#@a-!s$%S@r!#`&B1efT!t5&sQ1efM!s3&tO2S@!+P-%Q@t!tB&v!s4$s!tB&FfT!tB7w!#``C1efY!t6&xQ1efR!s3&yO2S@z!tC'y!tC&{!s4$x!tC&KfY!tC7!$IJ'fDQ2GQ2HQ!0fz%!x~$Q1AeS@}O1S@~!yM+f?O2SA0Q1;f?!sN&SA1fLQ!sO$A2!sO,G!yu$fG!sL+3fT!sL&!$;=+!wG%;fO!sL+5f\!sL&!$0C+f!'NI$fW!sL+7fd!sL&8!sL,_!sL%_!sL+!,|;0<lQ<nQ<oQ<p!#Ea0!#EU,!#Em-!#EO/!#Eg-!#EU-!#EO+!0KTA!s%&!&o?09{!-K'3!s8&g01jXSA:!s1%k!'aJ%kbSA;!#F5&A<Q8TO3SA=!&p5&Ug01l@SA>!sT%liSA!#Tu$AO2!-Kw$A@O3SAA!#Zc&!-L_8J!,<-24F!s/&!t^$QA<Q4KO3!u:'|Q!s|%B!s|2!#F`$O!/foA!s+%1Q2Uf9O2SACf:!&?/,!s2/2!sS&4Qf:Q32O4!0^t4!ss-:O2SAD!&?|/!ss/3!sS'4f:Q33!%M2&!#i<@!$$0E!,<i%[O2SAE!#i0&AF!$_FB!%#/:M!#hpA!0^W'?!y%%GQ2_Q!0'D'SAH!&rIE!s=8g01mRSAI!u~U3|Q7yQ2!$@-'6SAJ!$@hGg01n6SAK!sk$!+?a$?Q=?O3SAL!,9F$AM!,t}+!/{X+KO3SANQAG!'T}-!w6Y!xOL2@O2SAO!w-+P!saAAO!w^0!w[[Q!vhJQ:0!vG7NO3SAQQAO!vG-SAR!vJ~!vJ$16O2SAS!vJ+TQ!0]_/!uxy3?!ux77O3SAUQAS!yA~!tL&!,GK-!wsD2_QALO!#tfJ!#Ur@UQ!,I_-9TO3SA!#V$&SAW!u/B!s^$AV!|~&X!sr,9!sC+!}W%K!vl$!sN$!+zE0AYO!/hbvQi2q4__x!/bR$qi2r5__x1!#qq$r!s+$!/i,E!s%+4h!0`w%;f:!#@~&@0g01nYSAZ!#EX%A[!#LI&1Q3R!#[x,A\!#HR'f5O2SA]f<!#HG+!#?x+;O2SA^Q1;f;!#Fm$A_O2Q!s}'f:!sl,6O2f=!#I2,A`!sl,<O2f@!s^:7O2SAaf>!tL3f:f!/1j$f<Q1ef:f;!#C{$!#D{+8!#Dn$AbQ1ef9!s3&!,U\'QAc!$pU,1eQ!sN$Q21f:!0dv$!#Dz0!tI%!s+P!$q2B!0d'4!/F,$r!$Qb$!s+$Sf0Q1;fs!v{&!-^m&eO2SAefeflfs!$qg'!0cg,fffmftfNfEfkfDfrfCfyp,2HxO!#\B$!+Ow~!+Ow8?i2s2H!sJ%si2t3H!1'9%ti2u3H!02P%ui2v3H!t7&vi2w3H3!0k+$wi2x3H3!0kG$x!#i5Bi2y3H3!0jj$yi2z3H3!}E%z!s`E{3H3!#rQ${i2|3H3!/B,$|!s`E}2r!$$E$}i2~2q!s2%~i303H3!sK$30i313H!w3%31i323H!w-%3!#3:$vi333H!vi%33i342r!s?$34i352q!s2%5i363H!#3l$36i373H!/o?$37i383H!/l$$3!x-%ui393H!0am$39i3:2r!w>$3:i3;2q!s2%;i3<3H!0_:$3<i3=3H!101$3=i3>3H!1'Z$3>!sx$ti3?3H!1+,$3?i3@2r!s2%@i3A2q!s2%Ai3B2H!uQ%Bi3C2H!xB$3Ci3D2H!t\%!y}%!,f5$:i3E1r!s=$!z0%!&N5$!'Ac$=!s+$!tL%!$N4$@O:!#m05!-?E-O2SAfeQ!s&'!#lx+eQ?l!%>0/!#xK<!sr,!xp$\SAg!#mZ0N!#3[%hQ10Q4[O1SAi!s|$!#mJ,3RshQ?yQ?|Q@cQ@eQ@fQ@gQ@hQ@iQ@jQ@kQ@lQ!#Ua0Q@XQ@ZQ@[Q@\Q@]Q@^Q@_Q@`Q@aQ!#Y<1@AQ@CQ@DQ@FQ@GQ@HQ@IQ@JQ@KQ!#_h2~Q@3Q@5Q@6Q@8Q@:Q@<Q@=Q@?Q!#cN1@MQ@OQ@PQ@QQ@RQ@SQ@TQ@UQ@VQ!#]c0!#WY7!#W:$!#W/'Ai!#T;%Aj!#Vt?!#VU$!#VJ'!s],k!#V7@!#Up$!#Ue'!s^,!110+@~QA1QA2QA3QA4QA5QA6QA7QA8Q!#SH~!#SH4Q2!#S6K!#Q?'2{!#Q?'8UQ!#Q:&!-woA{!'DF+!su29|O3QA@!#R$P!&j#+!s616Q!09S$!,An<YO4!,gG'!s\,34!#QEH!,?t[AT!#KuAS!#Ku~!#Ku4!#F+%8Q3qO3SAm!#I1+AQ!#H{gAF!ugBE!ug~!ug78!uY-UQAE!uY8!uB:!#I9A!#I'1!&:d$!~V$!#Hu+SAn!#HohQ!}i5!&X7$4hQ1;f6!#H%&!#Gp'1ef5!->b$Ao!#FD+4O2SApf8!#Gj67O2SAqQ1;f7!#`g'r!#G2+7Q1eQA]f9!sb5ef5!#9x%sQ1ef6!s3&t!#Fb+t!#Fb1!#6W+!#F=df0!#EU/1S!#EJ%!#EF%O!#=S$!#EA~!#EA9!s+$!#?>$!$0K$!'~G$v!#Dw$!#DpH!#Di$!#DbH!#D[$!#DTH!s+$}!s+$~pB21!#DG%!#Bf$!#D3%!s2$3!s+$!#Bd$!#Bw$!#Al$!#A~$!#Cc%!s2$!#Cu$:!s+$!w:$3!t4$3=!s+$!#C;%!s2$!v8$3@!s+$!wX$3!wX$3!wR$!#Bn0!s8$!#BiJ!%HO&!#Bq5t!#Bq0ueQ!s&'!#Bq+fQ?k!%G]-!#BE,p!0-{-!#B6/2Rp!#B5%!$;h~!$;hX8xQ!%Ih$2!#?r%v!#A1<!sB$!#@n:!s_%!$Q?^!$;f4!-zbD!-y6,!#7I9!-z@C!#Z<'V!0Lv$!-z=,!#76N!u<,!-yi$9!'vU$ef!%Sz-!-yd@Q!-yN'Aw!s/$!$2@~!$2@~!$2@~!$2@;O:!%E'2!~B5!,Rp-O2SAxeQ!s&'!~B,gQ?j!~4-2FAQ:l!,F3%!$Fz$fQ!$Fo~!$Fo`!u#&j!#<G':j!#sz$:m!~?%y!~?>y!~??y!$Fy~!$FyQ!-YN$!$Zm'!~AG:sQ9;!~A%:p!#E3+!$G+Hf!-{n&XO2SAz!#@D+z!v{&!,-a&!$G=&FA!$G='A!$=En!$G=~!$G=~!$G=T!}t5!,;4%O2SA|eQ!s&'!}o,hQ?i!%;E/!#X~<u!#Xy-}!#=Z-!-Wn%Q2uQ;Rp,2Rs!$G+%;RO2SA~!$G+~!$G+a7^O2SB0!~>=!sB$!~>;!s_%!$G#~!$G#>;!#}7&!$G#;B0!$G#'B!s@%!%O#~!%O#~!%O#~!%O#~!%O#F!#:KN9[Q!%Eq$!-la%B!$pW=B!$p5>B2!#:9~!#:94!-l4B!%C]$!-k~R9a!#9K%9`!~%$Q!-kh=B!#DX$!#9J~!#9J~!#9J~!#9J>!%CH&!#9R5!,#6$O2SB4eQ!s&';k!#9R$O2!+}[3o6SB5!sl&!$kh$!$h;$?oO3SB6O3SB7eSB8QB7Q2GQ2S!$f'$B9QB6O2SB:Q2hQB9g020<SB;Q4{g021CSB<Q73Q2!0%j$eQ61!s/7QQ2e!#d3$SB=O3SB>Q2mQ5HQ<BO1g022`SB?Q7>O1SB@!sA-QB?!/-3'1SBA!sA0A!sO3SO1!s93\!s95aO!t_$!s9&!$mq+SBB!s,%Cg023eSBDQ5ZQ<EQ>7g0251SBEQ2UQ6hO2Q?\O5SBFO7SBGQ!v[%HdQBHg025QSBIp,2fxQ4{Q!v<%B>QBC!sq%Q?\!036$hQ6iQ6jQ6kQ5ZQ!0I}$Q5\g026\SBJQ7G!05~$BKQ2mQ<BQ6o!%4f%!s4+!-4c&!s9-s!s40t!s40u!s40v!s40w!s40x!s40y!s4+7U!s/'a!s/%g027eg028mSBLQ7SQ7eO3SBM!sM'!0%6%!s4&L!s{,6!u@06!u,06!u,06!u,,7f!s=-!u$06!u$+g029YQ4^Q7dQ<>Q7GQ!$@C&1O2!#lF$!sY&z!s~,6!s=-|!s=+<<!s=-~!sT,dQBMQ<=!ss/7!wL072!s403!s404O!z=$!z:$3!s$aSBNQ2mg02:aSBOg02;gQ!00$'7dQ7!uv$!#T|&1!&z&$QQBOO1O3SBPQ2qQ7[O1SBQQ!&]u25!s^$1!s%~!s%>2CO!0Q<0BR!s71!s$5SBS!sIETO1SB!+6M$BVQ!&b}5!uiF!sf$!t+8W!t#%X!t#48!t#&BWO1SBYO1SBZO4SB[!sP49Q10Q!uc$4SB\!sE&!&ch80QBSO1SB]O4SB^Q!&cp50QBTO1O!&cA&!&cd'!&cS7BZO!s=42r!v03B!0Uu,SB_!sY6!#a}%!sB8s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=84I!s=9M!s=9N!s=86p!s=9q!s=9r!s=9!vI96!vI96!vI96!vI96!vI96!vI96!vI96z!s=9{!s=9|!s=9}!s=9~!s=870!s=9!z'972!s=93!s=94!s=%!&l4+!s$cSB`!s51aQ2mQ>>Q7E!s/'D!s/'M!s/'P!s/'X!s/'_!s\-QQ>>!#7`$b!t%1cQ2!%0>&>>O2SBdQ!&jO$!sh%7E!ug%!s=0X!s=9P!s=9M!s=9D!s=&QQBd!#:m-SBeQBb!td&?`Q<BO2SBfQ<D!s4%Q?h!0;j$Bg!sz$!s@/gQ7\O4SBh!s@4fQ7SO4SBi!s@4e!0@],Bj!sE4d!sE,!sB4cQ7>!u9&!,??$Bk!u>/lO9SBmQ;r!#G`%2GQ<Ag02<mSBnQ2S!,DT$2SBoQ<DQ!s9,Q!s[$O4SBpO2Q2hQBog02>6SBq!#DE+2f!#DH%BFQ!,EG&8QBpO3dQ2gQ2!0Sr$[O2SBrf6f5f4f3f2Q6?QB9QB6!s+$!#II+f0O3i3F1lpB013FSBsf1QBGf0O6ON!0Oy-g02?7SBtQ6lg02@<SBuQBmO1SBv!0YA$7Q!0b;&Q5|f0g02A@SBwg02BHQ<Eg02CPO2SBxQBvO2O2Q6!vW$yQ!0`n&pB113E!t9%DSSBz!%8%,BmO4SB{!0\#?8n!tj%EWSB|!tj$O2O1SB}g02FYSB~!,?^$Mg02G`SC0!sI%3SC1!0R-%!$3o%C2i3G1R!v/$GSC3!0_%%TQC3Q6Zf0!s1$2Q27Q!v+$QBvf1!uw+ByQ!,Em&!/|,$Q63O3SC!uZ3Q!uC=1QB}Q!tc0!tE%!t<+3!t<86!t<-5!t<M4!t<5!t&57!t&-6!t&M5!t&2!v]&!t&19!t&-7!t&M8!t&3!sT@9!sT0!vn&!sT<<!sT1!sL:=Q6LQ!0o8+8kO1Q5fO3SC8!s`&SC9!%Ou&SC:!sn=!,H/'BKO2O1Q!zi+QBPO3SC;!tXB>Q6LQ!tD-<!ve%ef0O1QC9!/ML%8kQ2U!si;?!uC0!s_$!uB%=!s|&!u=$\f0Q5cQ8mO6SC>!t]@!0[l'SC?Q6HQ6JQ6?!#4I$!s+$!0a790!#R0%O5SC@!sx+A!sx0!tY$bf1Q6Gf0O6SCA!0]F:@!tX2BQ6OQ6P!tX&6L!tX3!sa-Cf0!t@3SCCf1Q6N!tC%D!s`;B!0^c/SCEg02HcSCFQ5TQ6YfCQ3g!tD<!sb2!,Z|'!|9$CQ!0tb$pO3SCH!sA3sO2Q5tO3SCI!sA3vO2Q5xO3SCJ!sA3!0s/0SCKQ5{Q!0qK-E!}V+!#}h,`SCLO2SCMO2SCNO2SCOO2SCPf0Q3gQCHQCOg02I=SCQ!t9,iQ5QQ5k!0dm&QQ5kO2dO3SCRQ5{eSCSO2SCT!#7r-I[SCUQBNQ!sB%V!|,$!0'~%2J_QBLp!-cI+itsO3SCW!2]s+CXO1SCYf?QCSO1SCZ!#;e%CYO2SC[O6SC\!u`&CTQCYO3SC]!y4&CYQ5S!sC%f0!w:$!xt'^g02KeSC_!|^$SQ5KQ5KQCXQ5o!%ZZ&S!$7~%5KO2SC`!%E3&nQ2!/\%-!tw+Q5o!t,&\SCa!#i;~!#i;W!u#&Q5n!u$1SCb!#iB<!sB$!#iB:!s_%!$/n{!#{oE!$e9%!156%CcQ3KO3!/ar,KQCc!/owI!s+$!0&P4!vT'44!0&V$SCd!%XL$ef2QC!%%,&!$/D1!y'+Q1o!{A&O!$/V&Ce!#fa$!#fs,!%:p~!%:p~!%:p~!%:p0CfQCWg02LBSCg!#330!|v~!|vG!&AM[!,-}+!/RZKC!'#a&=1!/RZ8Cif0Q2E!v?+3HbyO!%_Z-!x0&SC!t9%!x3~!x37k!wr~!wrI!$kg/!&]F,!+[DE!${p9bQ39O7SCl!$NyB!+[DO!t<=!$31B2_Q9=O!$N/'Cm!$N'W!$o9:7Q3dQ=KO2Q=LQ=NQ27!+no%3!/~u+!zS%!s+/!$Kz6!+[?@p,!/14%!+[B0!s+$!$#}~!$#}~!$#}J!&81F!/8F8!$\f0A>!s+$!$3&$0Q4vO1O2SCn!s?&9{Q2{O3!$]]'!s<+8T!s:52|O3!sw0B_O2SCo!s:&4K!s\$!s$'Q!2h;8!%/Z58Y!2h#==!{-$!}MB5!$<?T!$~c$2!1kD'!}MAg02MP!s?7O!&u$I!t=%!&h&/SCp!$[0Y2!+3/D!uG-O!t;%q!sZC!#3[@NQ3=!+{8+SCr!$^LY=AQ:]!+}Z[:7Q8\!sd\!whC2_Q!2mD+CsQ!/F3/!sc@CcQ!-V~-SCt!%#lc!/CjE1DQ>Y!#6_$SCuQ1=Q8eQ:d!#6w-SCv!+l$$!,#$%f7Q=f!#YY$Aq!/CM&3Uf;O2Q1;Q44!2b;$!&n:B!#8#B!+O;/!s+$T!#83$2;Q2=!$]-,!#GB+f5f9p+0!,|O$by!#8K'SO!$X#$!#8F~!#8FE!s+$!'J[&CwO5!-WZ$hfD!-%a$Cxf0O6i3H1QpB213HQ3gQCIQCNQ!#S?4r!#S?,r!#S?%y!#S?$zO2SC{!#\6+!#S:%!s=$|!#S:$tf?QCzO1SC}!#gJ&tO2SC~O6!#R`&{!#V=$D0!#ZH&t!#R`/t!#R`&QC~!u:&sO2f0O6SD1!u5-JQCM!u56u!u5-u!u5%D2!u5$D3O2SD4!u53!s=%5!#UI%g02N4Q4^!1N,%ave!$'&'2SD6O2SD7O1SD8f?QD3O1SD9!u^&D8O2SD:!u^+D4QD8O3SD;!u^&D8!u^0x!#U@'D<Q!#U;1D7Q5wQ!#U#'D!%;a$hQ2Uf0Q5w!#Ts'D=!#Ts~!#Ts\D6!tt$SD>!#Tg<!sB$!#Tg:!s_%!$?'u!$\mF!-{h&!xg+O3SD?Q7y!%7I&!/T4$!#TcG!x#+!$Qi$!sy+Q21f0!%2K,!#TR%!#TF$av!-Q<+D!&GS~!&GS~!&GS~!&GSAQD7g02O<SDAQD6!|1~!|1F!zNB!#O3QnQ!+p8/!#?2W!{B'BSO1SDBO2Q3=QD!3'}HD?!+1w+B]!+1w+!-I5J3tQ=S!%;s'DBQ1ef1!#6`-C!#>&$DC!t,%!$eu/!|'+p!+qa$!t/%!#V60D!ys%!$FJ~!$FJ42!#<^,vO2SDE!039&!#:J%KQCL!#:J5y!#:J,y!#:J%F!#:J$GO2SDH!#:J3!s=$I!#:J%!#jl$f?QDGO1SDJ!#<_&!#k,&2SDK!#:,+H!#kF-DL!#<k&!s:&!#:9/!sN+!#<w%DK!uS&z!#<w&M!uS%f;!%&o$SDN!s/%i3I3Hms!sD$!vf%@!s25i3J4__rc!s4$JpB0!s:$K4Hinv!s4$K!#3e&1110!$L&2012@i3L3Hfr!sS$L!sSEM2H!#|V$M!sRC!s+$a!#54'!sL-12i000i3N2e0!u/$Ni3O5Hacc!ud%Oi3P4Hac!uL%Pi3Q4Hsok!s4$Qi3R3Hfb!s3$Ri3S3Hv!s3%Si3T5Hpin!sk%Ti3U4Hsc!t0%Ui3V3Hs!sx%V!ti$f!s+$g!s+$hfAf0f=f9f8O9!uU$!-MJ$6UQ6[O1SDOg02PH!'5\$A!#>g~!#>gV!+w-~!+w-da!,QU/DP!%3p'=>!+vrK!%3L,!+u?bQ=WQ!+sR&SD!,1i~!,1i~!,1i~!,1iAf9f0O5SDR!y{$;Q@Bf!2T&$g02Qa!%yQ%0Q15!#65$Sf!1Z'$DT!sV,BO2SDUQ1;QDS!s3%V!$'g$!sE%DO2SDW!sE&EO2SDX!-W3&!&E#+d!$R}$!1YeA!1YZQfFQ!1Xv2Q6iO3!$T/$O4SDYO3SDZQ!1Ua&Q!1Tn;Q6oQ7<O1SD[O4SD\!sV'IQ2fQ7JQD[!$:',D]!sE/g02R?g02S1Q19!1$?$D^Q!sn%_Q7qO3SD`O3SDaO3SDbO3SDc!&@[+7uQ!1N`M!1NH~!1NH:g02T9!&#j,Dd!222%@E!#Wz/De!#5N@!1N`efC!-+v$DfQ1|fG!s3&gQ1qfK!s3&hQ!+yQ&fR!s9&iQ3\fU!s3&jQ40fX!s3&kQ4}f[!s3&lQ1BQ!1MQ%m!|Q-X!|u-I!}G-!}_%D!#3i~!#3i~!#3il!s+$mQ83Q!1Lu+Q85Q87Q8;Q!1Ed~!1Ed;DdQDe!/<gL!1DSl56Q1|Q57Q1qQ!-4\'1WQDjQ3\QDkQ40QDlQ4}f^!z5&m!+jI3!s%$!1C5?8Y!#kV/!1C06!%Ix05Q4QO4SDnf5!#=Z%SDo!#=]M!1?ubQ8iQ!1<e'3!38b&!#L0$3!y{%!}%5!s>%!zM%!#=l~!#=l~!#=ly!s+$!#c~%p!vb$!-n='!&HV&!1<GCQ8n!#=-zG!#=-BpQ76O!&>7%1!/>;=Dp!#<?%q!-oi:DY!1=X%Dr!#?\%DZQ7FQDb!#<R+8vQ!1<r~!1<rb!#4[$!#4O@!1<ReDfQ1|QDgQ1qQ!#;m,QDiQ3\QDjQ40QDkQ4}Q!#;Q$!17|%!#;Q~!#;Q~!#;Q~!#;QB!yZ~!yZ]!17{f!yZT!w2%!yZ~!yZ~!yZ~!yZESDs!y]~!y]_!16#e!y]T!%RX$!y]~!y]~!y]~!y]Gt!13h9DY!13h$Du!1%W'!s<&6O2SDvQ1<O2SDw!%DS'Dv!'5`$Dx!s4$uQ4x!$_w$!#<}2FO4eSDy!#<}+D\QDaf=!#?yHDp!tf$!t+%!0r$2!#>_6D[O2!#>\=D\!t]$z!t]-]QD`f5!&Y'+!un%D[O2SD{!u|'!15''D|O3O1!s|3]!s|$}!s|-_Q7q!+:W$!sv&^O2QD{!t_5_!sa$~!#@=,!14q0!143-!13e~!13e;!~dG!13Re!~dT!{R%!~di!%8|~!%8|~!%8|Q!s+$m!10h/!10E~!10Eb!z8G!1/xe!z8T!1+x$!z8~!z8~!z8~!z8ESE0QDsQDt!1+~5!1+v;DY!1+v$E!&oy,Q!#:$&!#9u$E1!&[3%!#9u4NO4eSE2!#6],!1+p09kQ!1'x~!1'xQ!{XF!1'~f!{XT!1&=$!#Oc~!#Oc~!#Oc~!#Oc~!#Oc|!1&>e!yZT!+iS$!yZ~!yZ~!yZ~!yZF!yN/!yf/!yZ~!yZF!1%#e!yZJ1B!#jD$Q!0~c%!yZ~!yZ~!yZ~!yZFE0!0~iL!#N9+L!#em,!#N9C!#M;'!#et>OO4eSE3!#<~,!1#:0!0~b0!0~F'!0}u~!0}u;!{l5!$TQ&!&Tn<!&=i1PQ!3R\'!sB6!0}kF!0}I57!s6&4Qf7!&h7%!$0UE!0{LC!&d{VAS!&d{2E!0|\ZATQ!3EoF!0|#D!0{R[:7Q3E!$\hE!4CWZ3OQ!4BW/!0y$0O!3F^tB012T!s+$!4?8E:?Q!&:P'<O3Q!&\T&Q2!&;0&8O2SE5f9O2Q4lQ!-IQ$9O2SE6Q27QE5!4>u'S!4>u'SfA!0xw-8!&:n/f9!0JW$E7!#\E'E!1mz$!3Fx$!$]3I!s+/!&ZSN!4?R8!0y7&Q1;f^!#]z$E8f^!0yF@GfMfZp!0yJ<!#8:$!$]u~!$]uP!0yPE!#N7$>O2SE9!#N7<9!#N7;QO4eSE:!#87,!0yU2!0xu]!0x[~!0x[;!#AKE!0xKf!#H#R!0x4%!#AK~!#AK~!#AK~!#AKB!0w`5:NQ:RQ!0rh~!0rh/:UQ:WQ:XQ!0qQ1!z&G!0qWe!z&%56Q:V!$3mFQ!$3f5!$Z22!$Iu03Q:[!4?p0SE;!#@9C!0pPe!'$a,!0mnZQ:eQ!0k}-!$3aS!|w~!|w~!|wv!s+$!$3a2!0l'P1eQDq!#KRMS!#KM@TO4eSE<!#:<,!0l0$!2#V&D|QD|!2#V0DY!2#V%E=!s]-!0lU0!0kp'!0k/~!0k/;!#Kv6!}`Da!3t+5:[O4O4SE>!}`D!%#XC!#J,^:`O7SE?!~#,t!~#Y!u}0:w!#Fe%3!#Fe0SE@Q27Q8`f5O2SEA!#F3+!/dj$Q!3f9+Q4k!#DG%BQ4j!%4|Pf0Q!#D}$!0ir'GfMfZO!}$%!#DP~!#DPR!#DA:UO2SEC!v2%!#D<1CQ4X!#D<8Y!|G$D!|G-!0ivL!0i`~!0i`;!#<oE!0iXf!#CsR!0gz%!#Cs~!#Cs~!#Cs~!#CsB!0gu1;5Q;7Q!0fA~!0fA;!$P^Q!0fGl!$P^K!#Co$Q!0cD$!$Mio!#{6~!#{6~!#{6W!s+$!#A-2!#eSKUO2!#6N$!$LBB\O2SEE!#@}>]O4eSEF!#6},!0cW0!0bv-!0bZ'!0b>~!0b>;!#@RP!#@0D!0aY,!#@0[!#?i,;G!#?ie;HQE@Q!#?I,!#?L$1fO2SEG!&Ff$!#?T&EBQEG!#?I^1S!#?H~!#?H_!&EP&!#?P:!{>$H!v-%!#?P1H!#\f;`!{Q$I!{Q-!0aE0!0`JN!0`3~!0`3;!#?`F!0`%e!#?`SQ!x&-!#?`~!#?`~!#?`~!#?`=!0_I1;XQ;\Q!0Zp~!0Zp/;^Q;`Q;aQ!0YY1!z#G!0Y_e!#\R';_!#?aNfp!#Yi~!#Yi~!#Yi~!#Yi`!0UcI1eQEE!#Yb'u!#?a>a!#Y]@bO4eSEJ!#73,!0Ue+:Q1>!#88&aO2SEK!s4'fO2SEL!st5gO!&V}$!sq$O2SEMO6!s$?!0S7,D!0Tn'?QDcO3O4SENeQENQ!0Uc%!t7,pO3SE!0Ty'!0Ur{D_!s/'!sn'D\Q!0U]:O3SEPO3SEQ!0U_1DpQEQO4SEReQERQ!0P/5!$k]{H!$k]AESQ76!0O`2!0QV'ESQ!0QN:!sD%7U!sD4|!sb-!0QN<ES!0QN>ESQ!0QF:!sb&L!sD&!0QN3ETeQETeQ<@QES!vq$<EO3SEUeSEVQEUQ3gQ!0NT$!0N<$!0Ms$!0MY$!0M?$!0Ln'!#|>$IO2SEWQ1;fI!#\>%XO2SEYQ<bO2SE!{I$[O2SE\O2SE]O2SE^O2SE_Q!0Kw~!0KwA!#9+E!0K}f!#@,R!0IS%!#@,~!#@,~!#@,~!#@,ASE`!'Lg/!yi~!yi^!0HHe!yiSDmQ<mQ!0E_$!#?o;!yu~!yu~!yu~!yu3!s+$!#?o'SEaQ!0Ee$E^Q!0Ee~!0EeA!z1G!0Eke!#4tSu!vS-!#M{~!#M{~!#M{~!#M{<!yZT!yH/!yf5!yZi!0EVf!yZ3WfO!%7S$EbQ1a!ya=!'5x$!ya;!w#%!ya~!ya~!ya~212mO4SEcQ!0BA$E]Q!0BA~!0BAA!#4TF!,~8e!#4TR!,~80!-/;0!#4ih!$p^~!$p^~!$p^X!yo~!yo^!0?fe!yoT7Q!0<U,!yo~!yo~!yo~!yoSO4SEdQ!0<[$E\Q!0<[~!0<[A!z-F!0<af!z-T!']l$!#BM~!#BM~!#BM~!#BMB!y60!yfF!#4b~!#4b+!0<He!yZ>40!yZ$}!$gz+!0<H4!0;zI8Y!'v7%!$FV'!#zgB!$Eg,!07k\Q!06TBp+0!6@v$!06W0!|0~!|0~!|0~!|0EO4SE!0`-$TQE[Q!06]~!06]A!|GF!06cf!#6{S!w=%!#`@~!#`@~!#`@~!#`@Cf!#Db~!#Db]!06Je!y]T!00t$!#4P~!#4P~!#4P~!#4PCQ!00z$EZQ!00z~!00zA!ynG!01$e!ynT!$-n~!$-n~!$-n~!$-nH!yZ~!yZ^!00le!yZT!0,S$!#4J~!#4J~!#4J~!#4JGEY!0>F%EWQEX!#Aq~!#Aq]>Q1<fa!,Vo>!sI%f!,VT?!sJ%k!,V9,!z'SChQCif0Q1;fw!${K$wfs!#Y9u!#4z~!#4z~!#4z~!#4z~!#4z51;fa!xQ%!z2=;ff!sI'!z2<;fk!sm+!z2W!&z3[!%-_:!0>}G!,kB'SEg!%/4,Eg!&z|H!u''7f1Q5BO2Q68!$L~3!/`D$Q1<fw!|V~!|V~!|V~!|VX!0>Q~!0>QM!|jF!&FOf!$,@S!#EB~!#EB~!#EB~!#EBGSEh!y]U!yW/!yi%!#EEu!08te!y]5Eb!#74@!%<K5!#bo,!&5{O!06whQ=_Q!04r/!$#v~!$#v~!$#v~!$#vCQ!04x~!04xJ!#qzF!04~e!#?iY!$f]8!%2IC!%2#O!04WXQ=cQ!03A/!#HU~!#HU~!#HU~!#HU~!#HU{!03Mf!{U~!{U6!%:xD!{U/!02~WQ=gQ!01h/!#GT~!#GT~!#GT~!#GTH!01n~!01nF!{iF!01tf!#_<S!0/X$!#ep~!#ep~!#ep~!#ep~!#ep|!0/de!yZT!$[5~!$[5~!$[5~!$[5G!0+v~!0+vM!#^dF!0+|e!ynS!0+|%!#Tx~!#Tx~!#Tx~!#TxCi!yQ0!yi/!#4M~!#4MD!0,0e!y]J!%y_'!0&s%!#4M~!#4M~!#4M~!#4MD!-<j0SEj!s3,!wc$!$pM%Q=!$u1{I!$u1Bk!0+=$El!'5=$El!0+=9Ek!0+=$Em!sO&m!0+=9Ek!0+=$En!sO&n!0+=9Ek!0+=$E!0,`%Eo!0+=9Ek!0+=$E!0,`%Ep!0+=9Ek!0+=$E!0,`%Eq!0+=9EkQ7<O2SE!0,`%ErQ5A!sO;=O2SE!0,`%Es!0+f9Ek!0+f$E!0,`%Et!0+f9Ek!0+f$E!0,`%Eu!0+f9Ek!0+f$E!0,`%Ev!0+f@O2SEweQEweQ=zQEkQ!+<c$!0+G'!0+6'!0'}'!0'l'!+Fq'!0'J5<Q5AO4SExQ!0&G0O3SEyO2SEzeQEzQ>9Q>:!{'{J!{'A!0'U$E{eSE|QE{Q3g!0$]-!tayK!|fC}Q>?O4SE~Q!0&</E}Q>AO4SF0!s>5CO4SF1!s>5EO4SF2!s>5GO4SF3!s>5IO4SF4!s>5KO4SF!2Tw%F6O2SF7O2SF8O2SF9O2SF:!0'K-!0'%-E`!#B6~!#B6,!'fG:!#;cE!0%mf!#;c$56Q>!%lsMQ!0#J$!%7G~!%7G~!%7G~!%7GTSF;!0#P6!%G0$E}!&_'$F!5hu$SF!3}3'QF!/$e$!/&G%SF>eQ>`!sW$!0#i+Q>b!-SR,E}Q!0#>&!s1%!-SD3E~eQ3gQF0QF:Q3gQ>fQ!0#$~!0#$;!{cG!0#-e!#K#R>hQ!/|W,!$jZ~!$jZ~!$jZ~!$jZ~!$jZZ!#6`^!/|ce!#6`YjQ>kf0Q>lQ4up+01A!z+/!#6xo!%_|~!%_|~!%_|e!#6m6BO2SF?!&nQ%!#6j&?!/~o+O2!#6g'!/z>-m!#6g1n!#6g+!/yz5F0!#6g$1QF9!&\>+!/y[~!/y[D!#T=F!$zO~!$zOF!/pQ4!#6v~!#6v~!#6v~!#6v~!#6v~!#6v+!/ype!#6vYqQ!/wW0C!#6v~!#6v~!#6v~!#6vc!/w]3!#6~+LO2SF!-TT$!#6~+@!&Dt,!#7'1!/w}-s!#7'1t!#7'+!/wa5F1!#7'$2QF8!&E2-!/wB-!$:AV!|<~!|<9!/wHe!|<X!$:Sp!/u_hQ>xQ!/sa-!%a|~!%a|~!%a|~!%a|V!/sg;!}p,>O2SFA!}p2A!}p=!/t/-z!}p2{!}p,!/sk5F2!}p%3QF7Q3gQ>|Q!/sU~!/sU;!}SG!/s[e!#Q^S~!x0-!#o$~!#o$~!#o$~!#o$;!#8;~!#8;i!/qRe!#AQX!/o=$!#6N~!#6N~!#6N~!#6NW!#6?5UO2SFB!&A>%!#6?&B!&Ad$!#6:1!/o^,!/oP/E}Q!/oB&!s1%!#6:43!#6:$4QF6!&%P+!/n{-Ei!{m~!{mj!/o%f!{mZ!xg$!{m~!{m~!{m~!{m[!/lr3!{u,\O2SFC!#?61C!&21$!{u2!/m5,!/m#/E}Q!/lq&!s1%!{u54!{u%5!/lq/!/km$?<Q!/k:~!/k:G!{rG!/k@e!{rZ!-#<$!#Rt~!#Rt~!#Rt~!#RtSQ!/iE~!/iEA!y{G!/iKe!#FFR!/h3%!#FF~!#FF~!#FF~!#FFB!/h42E`QF;Q85Q?CQ?DQ?!$bc~!$bc]!/g8f!y|T!wH%!y|~!y|~!y|~!y|ESFD!/e~$!/eN'Q!/ai~!/ai>!yrF!#?H$!/`J'JO2SFE!$8x$FE!/aoROO2SFF!sd&F!/aoSTO2SF!-~C$QFG!/ao2!{$TVQ!/]`,`!/]`&^!#p7~!#p7~!#p7~!#p7N!s+$n!&@0%!/]X;F>Q!0189KQF=O1!/]]<!$0{$!/]]'!/]O/E}Q!/]A&!s1%!#F845!/]A4Q!/]<+E}Q?\O4SFHeSFIQFH!-'_&!/[v?Q!/[q>!$>WxQ!$>W@!/]52!yI$!/]0LFJ!,sK$!#IR,pQ!/Y=??rQFD!#;e~!#;e]!/Xue!#3cSt!{s-!#3E~!#3E~!#3E~!#3E;!/VI?!|d~!|d$L!$H=AFK!+4g3O2SFLeQ!s&&SFM!#38%!|Q&nQ!s80!/W}0?wQ!/WZ:!/WO~!/WO;!|[G!/W@e!|[T!&0g@!#EB~!#EB~!#EB~!#EB'N!-nEN!-oAK!-noK!-pgN!-qcJ!zS5!/GF>!/FF?!/EF+!-nr~!-nrP!'WVB!s%/!/A]B!/AT+FO3!-oX28TQ!/BV+!'XA9!5W@$6pO2!t2'O!'X[+!t23JO3Q!/BR^ACf;!+L9,!s2/2!sO1D!+Lb/;!/BZ88Y!si03!t@11Q2Uf;O2!5XR-f;!/BWKAT!'5|Y3!/=/A!/Aw'3>O1O2SF!/=?~!/=?5!/@`-ANQFO!-p:eP!36b:>!8\30!u0:!/>N~!56R$qO2SFP!%S'&FQ!t~;?!t~G!wGb!/>f-AUQFP!wGN!xHA!y`$!/Iz'!w=D!'b;VE!'b;1!yH[!-v\G!%W}'!uC-!/>&2O!'`4nQ!s+$q!s+$ri3X5__x11pB013X!s;$!5ZaK!s%2AqQ27f<Q!/<{/Q!/=j$A]!/<u-Q27QA^f?O2Q!/=#->O2fB!/=#3Aaf@!sa-1;f?f=O2Q6T!'ab/!/Y3&!$nZ+1>f=!t2$!/YK$ef=f>O2!sD,Q1ef;!-uS$FRQ1ef<!s3&S!#sz+S!'ap/Q!sN$Q21f=!,?}$!/=Dc!s+5!'b%N!/=V33X!%]^$!s+$!,@l+AdQ1;flQ1@O2QAefefsfl!'b1&+01W!+kp%!/=]=+01Bp+01Fp+0!4st$xO!#CV$!'+I~!'+I8!-wQ~!-wQ~!-wQ~!-wQ~:!#Q{>FK!+Fi8O2SFTeQ!s&'!#PL+!/;Q0!/:{-AhQ!/:h<FN!/:h~!/:h~!/:hN!/:M>!/:2?!/9o~!/9oZp!'zMJF!#IL2!/9J'A=!/9,4!5z+9!/9c+!/:Z+!/:1-!/9ub!s+&2f7!#H:,7!/:&8!s+&4!sR0!/:7%!s9-!&CEO!#?cPFQ!#?c@FP!#H`~!#H`5!/9t0!#D?O!#G@\AG!#DV&!/f1\!/9t[!/dgN!#E~V:^!#E~h:_!+%80!/:c-!#ENmR!~m<8`Q!/9q,Q!/:`$Ap!/9r2E5Q!9>e$!/;B0!/:I':!sU/!s@$8!+#9:9!/[]$SFU!#D9+7!#D+%VQA!78G'QAb!#D/1V!/:iL!#C\ZRf0Q1;p+01W!%}=$!/;6,!#C3$!/;;2!#Bw+!5xU~!5xU?!/;E~!/;E~!/;E~!/;E~!/;E>!#Bz/!+;R6O2SFWeQ!s&'!#Bz+!/;Z^F!$+'~!$+']!/;Mf!#l[R!/8C%!#l[~!#l[~!#l[~!#l[A!/8IF!{F0>!{F:XeQ!s&'!{F,!/8^I!#~C~!#~C^!/8?f!{1T!#tfn!#~C~!#~C~!#~CZ!zzB!'eA1O2SFYeQ!s&'!zu,!/5d0!/5;C!/50~!/50;!z}F!/4~f!z}S!/3f%!$iG~!$iG~!$iG~!$iG~!$iGL!yZS!/3_e!yZT!$AC$!#5Y~!#5Y~!#5Y~!#5YD!/1^<!#5a/\!#=],!/1s$FZeQ!s&'!/1s$FJ!/1s2!-gK+FK!/-'$F[eSF\QF[Q!/1M&QB;!-hf/2mQ!8C5%!s/'B=O3O3SF]Q!//v-!/0{2D[O1Q!//o%F^Q!//j'EyQ!//e$!$7$lM!$7$3!/0g&F_O7!u_&`dQF`Q!/0_3F]QF^!tf&!/0_%!tgmN!tg4SFa!/1d8QBJQBKQBNQBPQ!/&d'!/$&'!/#2'!-~i'!-~S4!-~:'ExQ!-sz0O3SFbQBcQ!-qD'BfQ!-q$'!-po'!-p^'!-pH7D[O4Q!-oz/FcO9SFdQEQ!yl&2GQ!-oe3!sF$O4SFeO!-oe%Q!-o`1!wI%!y75Fa!x5+f!-o|,Fe!-o|%!-oqE!$>0xO!$>0B!5wh'3FSFhf1!|b3!uh%FfO7!-qJ4QBtQFgQBuQFdO1SFi!-q@7QBwQBxQFiO2!-q+&Fj!-q+1SFk!sv$!-q&'FgQFd!-h@<!-q#&FgQB|!tL&lO2!-i2$Fg!si$C0!s?&mO3!-mu,!$Nx$3G!-pe'!uA+!wIzP!wICnQ!vX,!u~4n!u~InQ!uv-n!sa%!un9!-sJ'!uk~UfR!ukCo!uk?o!ukIo!uk/o!uk9!u]~2UfS!u]CpQFi!-wE,FjQ!-w15!uo,p!uo@!'hA&Fp!uo/p!uo7!-wY+!uoyU!uoCqQFi!-xx,FjQ!-xd5!-|Q+!ttyV!ttCr!w6@!'l3&Fr!w6/r!w68!u],6!u]~!u]9W!u]Cs!u]@5!u]'s!u]/s!u]5!-|-'FjQ!-{r5!u]~!u]$Z!u]Ct!u]@8!u]'t!u]/t!u]6!uC~!uC+[!uCCu!uC@9!uC'u!uC/u!uC3!~e&!uC~!uC$]!uCCv!uC@<Q!'yN~f^!tlCw!vb/w!vb4!/%qE!u/y_!u/Cx!/'8,Fx!u/$BPO3SFy!u2+!/&j2C>Q!/%G'CAQ!/#y'CDQCEQ!-~c0CGQ!-|A/!-:H%!-{i+!umye!umCzQ!-|x%CYQCZQC[O6SF{Q!-|%-C^Q!-{f7!-{R-!-{0~!-{0;!#XWE!-ztf!#XWR!-x&%!$\r~!$\r~!$\r~!$\rC|QCWQ!-x'~!-x'I!yq%!-uw~!-uw:!s+$mSF!%S5~!%S5L!$K^7!'SM3!-=R,8Zf4Q=>O4O4SF~!$6wB!+gg^=AO7SG0!sgC!-w:D!t1:8\Q!:P?F!2Us,!-ve&O!-fq}!+Pj$27Q3eQ1;f2f!#GY&f8Q1>f5!&?-,8ff:!s0&!8AZ%!-wD=!s+/!$0U<!-fO53YQ1;f}!+5:$G1f}!4T+2lf!-fJ+!-wo%!#3s$!$0M~!$0M8!%VO~!%VOj!,71>!-x%6!-wq'2z!-wq62z!-wq42z!-wq-!-wf+F!-wf\!$e:-!9i368Zf5QDn!$BkF!-ulDC!+tG~!-sfG!-uT[:8!-uTa!9`,]Cs!,@P0!-tR0!$?ja!,?<QCuQCv!$>~%6!$>~4Aq!0q^$>f5!-tg';!#4r$!&KJ%!$?:$E6!$\i%Q44!9^>%!-tgM!#5JHN!#5P4!s+$U!-u#,!$?0%@Q5AO2!'e}%4b!-u946f:fnf{p+01H!#EK$!#5q'SO!#5`$!#5l~!#5lK!s+$!&@N&G2!-uC%!-u9$!s<$!-u43!-ta'FzQ!-tV'QC}QC~O6QD0Q!-s^:!-s3'FzQ!-s$%D8QD9QD:O6Q!-r7-!-qyFD!%N\~!%N\]!-q[f!#KNRD!%N\~!%N\~!%N\~!%N\HD7Q!-o=~!-o=>!yc%!-k%~!-k%:!s+$m!-k/%!-j}>!-jR'FzQ!-jG1QDJQDKO6QDLQ!-i73G!${w%!s=$!tm%@!s29!-i$&p!-hxGp!-hqGp!-hkg!tl$N!s+$O!s+$P!s+$!/'z$R!s+$S!s+$T!s+$U!s+$Vi3Y3Hs!#s<$Yi3Z3Hs!$rj$Z!$,vA@i3[3Hk!tk$3[f0O1i3\1e!sV$12p01021113\1112!#Vu$pQ6!,v;-5[!s3/!9G^<!9A93eQ5_g02TjSG4!#yx&_!2Qc$G5Q6!#^J%Q6<QG!#nK%g02UEp!9IB&f0O4O6i3]2Le!u4$]!-jW$>Q6?!07<%6@!#^{%!9CaF!9CJ3aO1SG6!9CJ'G7!9CJJa!9CJ$G8QG6!/ZC&aO!9CJ0G8O!9CJ&G6O!9CJ/G9!+\G%!su-!9CJ&a!9CJ$G6O3SG:!uN&G8Q6RQ6SQ!9Am$6WQ!9AXJG8!9AX8G;O2SG<f0Q!9AK76\QG<pB112f!s+$g!s+$!9@f&6]Q6^Q6`Q!6<u+!-c:3!6:1+!+c|'!6:U'!+cs'!+d,'!96h4!+dc'!+du'!+e/'!95#,2fQ7cQ!94]&G=!$'t'3SG>O3SG?O3SG@O3SGAO3SGBO3SGCO3SGDO3SGEO3SGFO3SGGO3SGHO3SGIO3SGJQ!8e:1GIQ!8Em1GHQ!8DJ1GG!70q0NQGFQ!8+L1GEQ!7i$1GDQ!7RD1GCQ!71s1GB!71s2GAQ!6~,1G@Q!6gy1G?Q!6]N1G>Q!6As-!vN,!#:D~!#:D9!#@{?1;Q5^p!6Uy$GK!#A/<!sB$!#A/:!s_%!s1$!2<V~!2<V-!$hF@Ng02UeSGL!/41+9;O3SGM!%/L2!sn@GMQ2_!2=/+O8SGN!#N6FSG!0zN&6=!8eJ%!#Yj%P!#Lp$1e!9\}&GQf!0jS7SGR!6Mk&!#Z9$e!%\o/!#>?$!#>Q$!#>c$!#>u$!#?5$!#?G$!#?_$!0Ut~!0Ut~!0Uto;Q;jQ;h!+tx06lQG=O4eQ!6KZ@Q!6KU8GJO3O4SGSeQGSQ!6KP1G=Q;qO3SGT!6If4GTO4SGUeQGUQ!6>o'<KQ<gQ!5~a-!5ms-!5ZH-!5DY7!5=d~!5=d~!5=d~!5=d-!/`|D!$tvBGLQ!#3C'SGV!#3F'!5<3\SGW!u$36=f2QGPO2SGXQ!5;NHSGY!/_89fhp!/_58!#3B~!#3B~!#3B~!#3B;O4Q!43[/!4-]%Q!4'&%!4&`$!2DG$!0X]$!$M{@!0X@42fQ2!0X@,GZO3SG[!087$O7SG\!$LK$G]dQG]!$LK4!sQ%!0V+GQ!0V#%aO1SG^!$KN+Ba!$JV+BlO9SG_QGT!$If=!sF$O4SG`!$If:!u7'!$IJ,G`!$IJ@sf1QG\!$GS86lQBuQG_O1SGa!$GS>Ga!$GS+Gb!09Y4!$21-lQG_O4SGc!$AfB6lQB|!tL$O2O1SGd!01_,C0!s?%3SGe!$Av/SGfpB013GSGg!$GY'GgQG<!$Dt$Gf!uR,Ga!$@y,Gb!$@y5!ts=1QGdQ!tJ0!t1%!t$+3!t$05!t$M4!t$5!sn,6!snM5!sn2!uy&!sn%7!snM8!sn3!sT@9!sT0!tB%!sT=<!sT1!$4e;G6!06n,Gh!084'Gi!$5AClQG^!$13$!07}D!t51j!vB%!$49$Gh!07}HG6Q!07j<Gk!tJ@!047+Gl!07jA!07S/!sa/!tB$!07S,Gm!#SA:@!tA2nQG9QG:!tA&G6QCCf1QG8!sm%o!sm;B!#T0/SGp!$7;%G;!06xA!s]1q!$7a2\!$5vVCf!$/B7!/{V~!/{VL!#rA0!%>:1{!5n?6!#A~M!#AQ,!#uHP3bQ:`!#v-[=A!$+/G!5;;,!$+/+!#CEX!s+$!$+#6GXQ27Q67!;NP%f6!5k\$!$'r%=VQ!7hA,!$'kC!#D$=!s+$!$'_+2;!#D-2n!$'Q2:!uN$!#tc~!#tcEQ!/jn'!#tQ/!/RO&p!#h>~!#h>~!#h>[!s|$!/Q>FDOQDRQ!/Gi$DUQDV!#:t$DWQ!/GA'!/Ek7!/EM'!,Ew+_Q!#_n$rO3SGsO3SGtO3SGuQ!//U1GtQ!-qh1GsQ!-pC1GrQ!-oW1GGQ!-o-1GFQ!-_a1GEQ!-Is1GDQ!-8t1GCQ!,}p1GBQ!,}K1GAQ!,t<1G@Q!,dO1G?Q!,\61G>Q!,L;-!#`,~!#`,C!#z0E!#`#f!#z0RGOQ!#\q2h!+FC~!+FC~!+FC~!+FCP;QELQEK!,Rq3!#\w$!,RfYGu!#\y$veQGv!#\y%!,RW'G=QEPO3SGw!,Q$4GwO4SGxeQGxQ!,Lh-E_Q!,=u-!,0S-!+zf-!+ju7!+dA~!+dA~!+dAvGWQ!#Z=<k!#Z=9!%@q~!%@q~!%@q~!%@qB4Q!'b{/!'\8&!'Z|%!'YN$!&BV$!%%@RGZ!#Z5$yQF^Q!%#R+GzdQGz!#Z,5y!%#R3!$~M>!#Y}-!$}U-FcO9SG{QGw!#Kx%!#Y}7{!}w&|!#Y};!u+%!$|I-G|!#Y}?!$zi6!sl'!$zi@G{O1SG}!#Z<?}!#Z<,~!$zi2H0Q!$zi2G{!$ziJ!tL$H1!$zi4!s?%2!$ziIFnQ!u9,!t_4n!t_InQ!tW-!$yJ$!tO:!#[T'!tL&o!tL?o!tLIo!tL/o!tL9!t>'pQG}!#\i-~!$vdB!tP?!$vd,!tP-p!tP7!#]9'FqQG}!#]9-~!$uE?Fr!tP@!$s~,!tP-r!tP8!t>,!$s~=Fs!t>@!$r_,!t>-s!t>5!#^1+~!$r_?Ft!t>@!$q@,!t>-t!t>6!s|1u!s|@!$oy,!s|-u!s|3!wz&!s|,v!s|@!$nZ&Fw!s|/w!s|5!#^xCFx!#^x&!$ke+!#^R3GkQ!#]B'GmQ!#\3'GoQ!#[P3!#[&3!$izX!$cF9!$`[~!$`[U!$NN28W!#Zk'!$`Af!#[5D!$`DD!#[W<!0I5]:8!#[WG!8gN,!$``-!$`bgB!$Rw?E@Q6=f3QGQ!$`F&!8D~&6!2EO$27f:Q1>f6!$`u,:@f<!s0%!2$E&!$`uI!#3w%!$`{H!s+$U!#\H,Q!$`z8q!$`|4!%e%$!$`|~!$`|L!$R&8!$Eo~!$Eo~!$Eod!tJ$Yp!$EaGp!$EZ'!$EU?G6!$EUU!$CD3eQ5_Q!$EP-61O3SH3QGK!zy%QGKQH!%t7%g02VL!$EP'!$-u~!$-uVG!7vv$!#ZB5!#Z<9f<Q2JO1Q1|f@!s0&qfD!s0&afG!s0&WfK!s0%3\fN!s0%40fQ!s0&}fT!sN&!$;WE!$9y%!<TL%gQ2i!$Fm%!#5>;!#[O3W!$9BZ!#PU<!s@W!s+$!$+H~!$+HAO6i3^2Gt!|;$^!$No$_1g!|@3F1113_!s[$p!vo$!#fk%!~>7!uU'!~d+h!sLH_!#32B!}F=!#BL$p,1R!0St$VlO!:jl+!#J}02eQ2U!$P9$XHg02Y`!:}E42[!#zW&!{N$!$MS$hf0QCR!1-A%!s>3y!1->%!s>2D2!1-;%!s>3F!1-8/!#Pw1!:y9$DFQ!:yp-5}!0C^,}!$Nu$!sF0~!sF-~!sF/Cy!sx'2!s8'RQ!:z42Q61O3!#R+/!:y`+!#5;,i3`2Rx!wU$`!s+%i3a4B1!wi&ai3b2P!s2%bi3c3P!2T6%co").
Qed.
End Pull.
End FXG.
