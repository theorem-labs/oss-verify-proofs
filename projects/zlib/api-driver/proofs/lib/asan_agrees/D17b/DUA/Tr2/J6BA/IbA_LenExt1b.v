(*            (shared C5               , rules               ):                                 ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* ZIB_A, arm group LEN (g-residue,           ): NEEDBITS(extra) for a length code's extra bits on the dsl ASan image
   (part of the ASan twin of                's dist_arm), in the footprint form:
   - lx_have: from the loop head lx_H (+0x19c0) with have != 0 to the pull lx_P (+0x19dc);
   - lx_call: have = 0: in(s9 = in_desc, &next), ra = lx_R (+0x19d4);
   - lx_ret_ok / lx_ret_null: from lx_R: on to lx_P when in() served, else to the in() failure stub;
   - lx_pull: from lx_P one byte off next (its shadow: 0, or a partial granule the byte lies in), &extra's shadow
     checked through s6, hold += byte << bits, bits + 8, have - 1, a0 = extra (s3 = &extra); bits >= extra goes to
     IbA_LenExt1a.lx_D, else back to lx_H.
   zlib 1.4 (unit-d           , listing s1/dis, inflateBack + 0x1980 .. + 0x19f8): lx_H = + 0x1980 (`bnez s5`), lx_P
   = + 0x199c; the call takes in_desc from frame 432 and jumps through s10 (`jalr s10`, s10 = in()), ra = lx_R =
   + 0x1990, which first reloads a3 = &extra's shadow byte from frame 344, then `beqz a0` to the stub + 0x2720. The
   pull: hold in s11 (x27), &extra's shadow byte in a3 (x13), the shadow base in s9 (x25). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_LenFast2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_LenExt1a.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_IbA_LenExt1b () := KReplay.lz_vm "#$LVC56Stdlib6ZArith6BinInt1Z=pow_le_mono_rK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI3!sKG1!u&<>pow_pos_nonneg!sN<2lt!uG@!t0=2le!sB<3powI!s}+4Init5Logic4True00!s_<:pow!u%'4!sJ&9micromega9SatDivModCZ_div!sP&!uZC3div!sC=add!sC=sub!u>83and00K!sA72eq01!s[29Datatypes:comparison!u}>7!sL%eK!sm;4list01I!vB5:ZM!s1';!s|%Proof00I!srA0K!sr56VarMap1t!uG/!y;60I!sb?!t$75Tauto8GFormula04!sh6=Ring!uC+7!sQ'0C!su;5eKind!u^=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!xy@CZ!sT$Checker_sou!vG?bool!{D4!sF31I!{d;0!tZA=!tZ0C!yQ<4find!{hB2K!{hM2!wRD5Psatz06!sOK2!tl<3nat!sEC1!u2N1!}T@3!sD@2!}6F8!{1E!uD=6option!t7H5!{wI3!t^E3!t<F3K!#7c;!#:w<7div_pos!tQE7!#<%=N02!t0<Bdiv_lt_upper_boun!#9y=mul!tXE5C<9OSSVerify6!yJ$s4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr24J6BA7IbLib6a?shadow_of_range!w0F6!~l9or00C;!tia7S!t\$A3SHB!srk9!uX+C!u-76eq_ind!vsc3D6A9!t@%Sym=!vt,div!t&q7sh_byte!s|g6Segs6a8s6a_segs!#869x!xHm7addr_okI45stdpp9bitvector;definitions2bv!#@T=!#43&0C8!tcT8PropExec3rdnC9!sfT2E1:SymEx2Expr2zw!#6%C1C4ELinuxProcessSemantics?!s<26BvBase=bytes_le_to_Z!sc;5Riscv7Prelude5bvmapI!uEU4LibA5ExecF7mstepsF!vua4mkst!zYn7s6a_rom!#63<leb!u#V7CatExec6w!w5$!wjSZ_to_le!}?$s!vN`getrK!{sD1!#:|7!#My$1!{,Y9!{,%Tac6reg_in!#D3A2!#CE'!wI&:!s,%_dec;Z_le_gt_dec!}m26Specif7sum!#EB$!#Pt<gt!#7H78!#7H$_r!#K_=N00C!vc@;bv_unsigned!sPA5bv_eq!sJA4BvWf!u?<6eq_dec!uC83no!#T4,5Lists7ListDef6Forall02I!x?X6!x?%8sidecond00C!snac_denot!yuc3mkEC!#GE;app!z~dNoVals!smc2F0!uadF0'K!x'i5K!#:;b4e!#IB$!t^i3!sn`6region01!uLj:!snj1!v<j1K!#=>?5Instr;branch_!sX$2!sXT!y$k3!~uZMemRel<cell_read_at!#OHH!#N><6modulo!sF=of_nat!sF<9mod_small!#VZ5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!#:w8!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#HJ;3nat!#cT>add_0_r!#H$de!#NQq<sh_apart_sub!t%q6sh0_rd!#=mB1!#<}_9scs!#<~h=!t^%_o!{t%!stb7pins_ok!#bA<prod00I!#4kh!#c1=!t6$1!z8ev!v2d8vb_go!#?ye8f!soj7rg!so$I!#=[f!#E-`7flat_ok!#DA<snd!t0`6sok!t/@fst!#OWJ>Riscv!sE+8store_ok!#:Q<to_na!}[d>symex_!t='!#Z72Peano2l!#v^54Znat5Nat2Z6inj_le!#8?A7!#;a%!zjd!yy&!zjW!#W,,6acc_in!ska<rng_acc_litZ!#f|@mo!#eg<=mod_pos!#f6A!sM$neg!sM25!#<n$PreOmega1Z;div_0_r_ext!sL>mod!sL'!#n\J4!#g]=3Pol!#V>-!#w{53!t6K5!sOK7!#gnE7!#ibD4!#bo75False!#45Z7!zp%F7accs_ok!sla8run_accsC=!zoU!#k\3<IbA_LenExt1b3FXG5lxL_C!}Qc4RVal!skc;entry_state!#6Y;6length!vra<symexF!#zY$!#N__9sym!u$%!#Q0k@!#NvF5aluop!#S:Z!tB4<!#=M`s!x$$00K!slg1I!wWj!#?+`3run!#?m`reg!~]]!v3+_reg!#B|dchanged!sndsr_pins!uJ`5sr_i!#B_ainv!vyc4s_pc!sh`9mem!#MH^!v-+_log!#kF72ex01!#i&;tra!wQb6sr_ge!u5Z!#3L-zaluC3!#iH$7tactics<f_equal_hel!#eYV3J6S7InflMem>zalu_sll!#Z'$!#>;E!#Nfd6szwrap!w#]Aux>!sj%32!#\3%!#Umo:addr_slow!#^?<4land!#a@S!#9Nj;!$AoBmod!$Ao1!#Bn7proj!$/%<6leb_le!#abH6!smAgt!#BFx4lx_P!$0#g!t%/a4lx_D!s}yHC>!v#xPull7lxp_mem".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*             (    , proof only): keep only the Z-arithmetic facts before a whole-context Z.div_mod_to_equations
   (w55 Ltac profile: 72 percent of InitBlk6a's run-320 sentence was that tactic generalizing every division in the
   context). The 11-15 tactics stay as the fallback of each first [..]. *)
Local Ltac is_arithZ T :=
  lazymatch T with
  | ?A /\ ?B => is_arithZ A; is_arithZ B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arith :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithZ T then fail else clear H
         end.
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
  lazymatch type of Hms with ?T => first [exact Hms | idtac "HMS" T; fail] end.
Local Ltac regv HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q;
  first [reflexivity | f_equal; rewrite ?szwrap32_small, ?szwrap64_small, ?zalu_sll_small by nia; lia].

Definition lx_P : Z := (addr! (AddrA.f_inflateBack + 0x199c)).   (* the pull; 1.3.1: + 0x19dc *)
Definition lx_R : Z := (addr! (AddrA.f_inflateBack + 0x1990)).   (* in()'s return; 1.3.1: + 0x19d4 *)
Definition lxP_C : cfg := CFG [] [] [] [lx_P] [].
Definition lxI_C : cfg := CFG [] [] [ELit AddrA.f_ib_in] [AddrA.f_ib_in] [].
Definition lxN_C : cfg := CFG [] [] [] [pcb_innull] [].
Definition lxL_C : cfg := CFG [] [] [] [lx_D; lx_H] [].

Lemma lx_R_ret : ret_ok (zw lx_R).
Proof. unfold lx_R, ret_ok, v_jalr, jalr_tgtZ. apply bv_eq. vm_compute. reflexivity. Qed.

Lemma lx_have : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (have : Z),
  getr R 21 = zw have -> 0 < have < 2 ^ 31 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw lx_H) M s6a_rom) (mkst R' (zw lx_P) M s6a_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros RNG M R have H21 Hhv. unfold lx_H, lx_P. symex_pc_lit.
  symexF_open s6a_segs lxP_C 5%nat [true] (@nil (option expr)) [(21, EVar 32%nat)] [(32%nat, 2^31)]
    NoRegions [have] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1980))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-XV" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  intros q. first [exact (Hfr q) | apply Hfr; reflexivity].
Qed.

Lemma lx_call : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA NF CP : Z),
  getr R 9 = zw FA -> getr R 21 = zw 0 -> getr R 23 = zw (NF + 32) -> getr R 26 = zw AddrA.f_ib_in ->
  0 < FA < 2 ^ 59 -> 0 < NF < 2 ^ 47 -> 0 <= CP < 2 ^ 63 ->
  cell s6a_segs M (FA + 432) 8 CP -> rng RNG FA 472 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw lx_H) M s6a_rom) (mkst R' (zw AddrA.f_ib_in) M s6a_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (NF + 32) /\ getr R' 1 = zw lx_R
    /\ (forall q, reg_in q [1; 10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA NF CP H9 H21 H23 H26 HFA HNF HC C432 Rf. unfold lx_H. symex_pc_lit.
  symexF_open s6a_segs lxI_C 10%nat [false] [RVal (EVar 34%nat)]
    [(9, EVar 32%nat); (21, ELit 0); (23, EVar 33%nat); (26, ELit AddrA.f_ib_in)]
    [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^63)]
    NoRegions [FA; NF + 32; CP] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1980))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-XC" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; unfold lx_R; reflexivity| fr_done Hfr].
Qed.

(* zlib 1.4: in()'s return first reloads a3 = &extra's shadow byte from frame 344 *)
Lemma lx_ret_ok : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA n X : Z),
  getr R 10 = zw n -> 0 < n < 2 ^ 31 -> getr R 9 = zw FA -> 0 < FA < 2 ^ 59 -> 0 <= X < 2 ^ 63 ->
  cell s6a_segs M (FA + 344) 8 X -> rng RNG FA 472 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw lx_R) M s6a_rom) (mkst R' (zw lx_P) M s6a_rom)
    /\ getr R' 21 = zw n /\ getr R' 13 = zw X /\ (forall q, reg_in q [13; 21]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA n X H10 Hn H9 HFA HX C344 Rf. unfold lx_R, lx_P. symex_pc_lit.
  symexF_open s6a_segs lxP_C 10%nat [false] [RVal (EVar 34%nat)] [(10, EVar 32%nat); (9, EVar 33%nat)]
    [(32%nat, 2^31); (33%nat, 2^59); (34%nat, 2^63)]
    NoRegions [n; FA; X] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1990))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-XO" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (13%bv : reg) as A; rewrite A; reflexivity | fr_done Hfr].
Qed.

Lemma lx_ret_null : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA X : Z),
  getr R 10 = zw 0 -> getr R 9 = zw FA -> 0 < FA < 2 ^ 59 -> 0 <= X < 2 ^ 63 ->
  cell s6a_segs M (FA + 344) 8 X -> rng RNG FA 472 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw lx_R) M s6a_rom) (mkst R' (zw pcb_innull) M s6a_rom)
    /\ getr R' 13 = zw X /\ (forall q, reg_in q [13; 21]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA X H10 H9 HFA HX C344 Rf. unfold lx_R, pcb_innull. symex_pc_lit.
  symexF_open s6a_segs lxN_C 10%nat [true] [RVal (EVar 33%nat)] [(10, ELit 0); (9, EVar 32%nat)]
    [(32%nat, 2^59); (33%nat, 2^63)]
    NoRegions [FA; X] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1990))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-XN" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (13%bv : reg) as A; rewrite A; reflexivity | fr_done Hfr].
Qed.

Section Pull.
  Variables (M : word -> option byte) (R : bvmap 5 word) (NF S e hold bits have nx byte P L : Z).
  Variable RNG : footprint.
  Hypothesis H23 : getr R 23 = zw (NF + 32).
  Hypothesis H25 : getr R 25 = zw SHB.
  Hypothesis H19 : getr R 19 = zw (S + 116).
  Hypothesis H13 : getr R 13 = zw ((S + 116) / 2 ^ 3 + 2147450880).
  Hypothesis H27 : getr R 27 = zw hold.
  Hypothesis H18 : getr R 18 = zw bits.
  Hypothesis H21 : getr R 21 = zw have.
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
  Hypothesis AmN : LayoutA.amem_rng NF 64.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmP : LayoutA.amem_rng P L.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis Zp : shz s6a_segs M P L.
  Hypothesis Cnx : cell s6a_segs M (NF + 32) 8 nx.
  Hypothesis Cby : cell s6a_segs M nx 1 byte.
  Hypothesis C100 : cell s6a_segs M (S + 116) 4 e.
  Hypothesis WN : forall x : word, NF + 32 <= bv_unsigned x < NF + 40 -> M x <> None.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis Rn : rng RNG (NF + 32) 8.
  Hypothesis Rp : rng RNG P L.
  Hypothesis Rpsh : rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).

  Definition lxp_mem : word -> option BvBase.byte := wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 (nx + 1)).

  Lemma lx_pull :
    exists R', mstepsF s6a_segs RNG (mkst R (zw lx_P) M s6a_rom)
                  (mkst R' (zw (if e <=? bits + 8 then lx_D else lx_H)) lxp_mem s6a_rom)
      /\ getr R' 27 = zw (hold + byte * 2 ^ bits) /\ getr R' 18 = zw (bits + 8) /\ getr R' 21 = zw (have - 1)
      /\ getr R' 10 = zw e
      /\ (forall q, reg_in q [10; 11; 12; 18; 21; 27]%bv = false -> getr R' q = getr R q).
  Proof using H23 H25 H19 H13 H27 H18 H21 HNF HS He Hh Hb Hhv Hby HP HL HPL Hx DPN DNS AmN AmS AmP ZS Zp Cnx Cby C100
              WN Rs Rsh Rn Rp Rpsh.
    ltac2:(KReplay.run1z (kr_t_IbA_LenExt1b ()) [] "#:STp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp'2p'3g0000g000WS10g0015S11g001ZS12O1O1S13p,4bitsQ!sG$2?S14Q!s%&!sH&5O1S16O1S17g002dS18Q13Q10!sK/9O2S1:g003LS1;g003hS1<Q13O2S1=g004FS1>Q1<Q19O2Q1;Q1<g004bS1?!st$!sg$@O2S1ApB1000S1B!s/'CQ!sa&!st$Dg005?S1Eg005[S1F!sf%f1O3pB0000i202HapB0120S1GQ1DQ1E!si'!t1$H!t$%pB1!sI$Ig006?S1Jp,1S!sI&K!sW%p,1SO2S1LQ1H!s8%g0070S1M!sR-NO2!sw+!u#$OQ!vB0!s%+1!vN+PO1S1QO1S1RO1S1SO1S1TO2S1UQ1=!tz'T!vH'Q!vC&!sH$V!t<'S1W!s/'X!u['!v'%T!v',!u}'Y!u}1V!u%-!sF$ZQ1Jg007MS1[!uQ%0!t~$1!u/'!xu$\O1!s$%S1]O2S1^!ux&_!s~'^O2S1`!vK+Q1MQ!sK+aO2S1b!vH1c!vH%!zC&O2S1d!uw+!s;-e!u~/!s>-fO2S1g!ss'h!s/'i!v,/!sU&!v15j!v11f!v13kQ!y$$PQ1@p,2HPO3S1l!uQ/!sC&O2S1m!w[,n!xk1!|H$oO1S1pO2S1q!xN-p!xN3!sH$r!sq,s!s/'t!xN1p!uC5u!uC1r!uC3v!xN&jS1wQ!xQ$Pp,1LO2S1x!ty$2O1O2S1y!uG&z!sp'yO2!x=1!sH'{!{\3|p,2Hhg008GS1}!x2+holdO2S1~Q1;!s5&!w3$S20O2S21Q1}Q1~Q20Q1=f0!s1%p,2Hb!s?$e!s\%bitsp,1eO2S22O2S23!sD&22!s]&eQ22p,3HbyQ!tK-byt!sZ$4!sm&yte!{@-!s%5!}U%25O1S26O1S27O1S28O1S29!sA%:O1S2;O2S2<O2S2=Q1}Q24Q2<!tV%!s1$fAg008bS2>g009<S2?g009bS2@!#4u&O2S2AQ1=eS2BO1S2CQ1sfEQ!s3%DQ1hfI!s3&EQ1WfM!s3&FQ1Bg00:CS2Gg00:cS2HO1g00;OS2IQ!s3'oS2Jg00<MS2K!s8$<kS2LQ!s3&=IS2Mg00=mS2N!s;'>XS2Og00?7S2PQ2Pg00?WS2Qg00@7S2RQ2Kg00@bS2SQ2KQ1!us$Tg00AES2UQ!s<&3O2S2VO4g00AlS2WO7S2Xg00BLQ!t9&Q2QO2S2Yg00BnS2Zf0f2Q!vF$C`S2[g00D@S2\O2S2]g00D`S2^Q!s>$E:f0f2O2Q2\O3dg00Ef!tX%f1O3S2_O4S2`i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3!wz$i247__arith!s<$4S2ai258__sat112!s;$5i26!s8&09!s8$6i27!s8'6!s8$7i28!s8'3!s8$8i292H4!}[$9i2:2H3!s2$:f1f0O2n20010!s#$12!s/&i2;1a!sc$;i2<2H2!sW$<i2=2H1!s2$=!sc=!s^'>2H!~x%>i2?1H!s1$?!s]E@!u4'1!s8$@i2A!s8'!u|%A!uL'B!s>'4!s8$Bi2C!s8'5!s8$C!v0'D!s>'7!s8$Di2E!s8'8!s8$E!vl'F!w8'!t^%Fi2G!s8'!t^%G!s+$5Q1:Q1CQ1GQ1IQ1KQ1OQ1UQ1XQ1YQ1ZQ1_Q1cQ1dQ1iQ1jQ1kQ1lQ1nQ1qQ1tQ1uQ1vQ1zQ!#4]%Q!#4//>!#AD'7O2S2b!#4>0!#3{-!sB%!#3{,!~h/!sC$!s1&CQ1sQ!~1$Q!~&$Q!}{$p-0!s%%Q2K!s%5g00FES2cQ2Hg00FeS2dg00GQS2e!sD%H:S2f!s1&cS2gQ!s%4g00IBS2h!#4c$iO1S2jO1S2kO1S2lO1S2mO1S2nO2S2oQ!s~$Q!sy$Q2jO2S2p!s4'hO2S2qO3S2rO3g00IaS2sO2Q2GQ2HO1O3Q!#4#+JMS2t!s\$!s+,g00JkS2uQ2Kf!vs$vf4Q2J!~k$O4f2Q!sA%5O2S2wO4f1!sc'!sI%f3!sG&6O2S2xO4O4Q!#4y+KIS2y!#3a+OQ2P!s%$QQ2M!s=9!#4w%KmS2zQ2KQ12O2S2{Q2UQ!s7%2!tX$|O4Q!#4m$}g00LPS2~Q2PO1Q!t=9g00M2S30!tYT!tC&!#BE%!#9t$31O2S32g00MVS33!tf'6O2S34!tf&!s{A34Q2Ug00N=S35!s7$2!t7'5O2S36O3S37!sq&O7Q!uSA!u7BTQ2UQ36!vO'38!suC!vE9g00N`S39!sB7f9O6S3:!tWB|Q33!#:#&7O2S3;!tb+<!u[E!x'XT!yN,!x-'2S3=!tF+>Q!uG::O6S3?!td~!td'1!td+@!td+A!td;;O6S3B!td/!t6@{Q33Q!w+-CO8!s$,Q2YQ2`pB212!#7d$!#98$3i2H4__x!#:i$Hi2I4__x!#;'$Ii2J4__x!#;j$Ji2K4__x!#<+$Ki2L4__x5!s4$Li2M4__x6!s4$Mi2N4__x7!s4$Ni2O4__p!t0%Oi2P4__p!t0%Pi2Q4__p!t0%Q!#7+@Q1;f0f3O2!#E#$f5f7O2Q1;f7Q1[f5f!}G$DO2!#I<&f!z3$EQ1}f:Q1>f6!zE&FO2S3G!sk$!sM$!s^$Hf<O2S3IQ1}Q3Hf>O2Q3F!#Gv-!s+>12H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Qf0Q1;p,2NFQ1VO2S3J!s6$1S!s5&!#RS$!#J'$!#H<%3Lp,2nxp,1L!#JR%ep,1S!sk$!#Mp&:p,2Hxp,2HLp,2Hep,2HSp,3HNFO@!xd$!#>d$!#>X$!#Ab%!s+$8!#AP$!#AJB!sR$;!#A?$!#A9H!#A3$!#A-H!s+$!tv%!#@n%!s+$B!s+$C!t|-D!s+$E!u<-F!s+$!#?~%O5!v]$f!#O4&!xk$MO2!#RA/!#P'&!sC$N!#Os,7!#Os'3M!#Oh'3O!s/'P!#Oh07!#Oh33Q!#Oh/!sk,!#Oh%3R!#An}=!#A_<!#N\3!#MI8!#A_:fP!#Li$3SQ3OQ2ai2R!#DC&!yk%R!wC%!w[-!yq~!yq~!yq@i2S!ul'!#Jw$S!s+$RQ3NQ3PQ3QQ!xM~Q1e!xM>e!xM?e!xMCQ!xF$!#7$,!#E+$!#E&&!#D:11!#D:%2O2S3T!#D8+!#@GZ33Q2{!#:]'U!#<{Y!#=|<4O6!#<;,3U!#;^>!yg$!#Nh$I!s+$OS3V!v7,!~4$f0O2S3W!#9A+2O2!#:?$>!s4&S3X!#8{?OS3Yf0Q3K!#7k$!#7f$<p,2HSO!|R%!|d~!|d~!|dX!s+$!|X&O4Q1gg00ODS3ZQ1b!w#$a!#7q&0!#d4&\O1S3[O1S3!s0$]O2S3^O2S3_g00O_!#cs$!}L~!}L/`!}L>`!}L?`!}LQ!}I3!}9$1O2S3`!}7C!#F=]!}N,a!|m;3O6S3bO7S3c!#F0I!~Q$!#M%$2{!#JJ&!x3$dO3S3e!#M%&!}\G!v>'!}C+!}S$f!v8%g!#=m&[f1!t0&h!#=#/!}K%O!}B-2HSO3S3i!t7$4S3j!zW%!zi-!}?~!}?~!}?R!|?0!|W0!|KpA!|K>A!|K?A!|KA3OQ3SQ1B!|E5!#:b$!|@,!{jDg00P@S3k!s7$Vg00PcS3l!#V#+O3S3m!#Uf'!zn9!t~$!s1$!#7~~!#7~~!#7~aS3nO4g00QA!#7B&^Q3n!#7<08Q13Q!#7r$o!#H`+3]!#H`+^!#H`+p!s/'q!#H`/3]!#H`4r!#H`0^!#H`2s!{F~;Q1^g00QmS3t!um%O2S3uO2S3v!{a=!sB%!{a:!sC$!{aD3pfS!#I%%w!#co$!#9;6!#91[3b!#W;C2UQ!|C'Q3lQ1S!|9%x!#9G'yO7S3z!#9%H3e!}@%RJS3{!s7$m!t+03\!t+%|O3!#93Xf1Q1;f0!#T0%}O2S3~Q1;Q3hQ3u!#9%9!zT$!$$%$!#92-4!~H&i2T!#JL&!|+%T!{r%!|+-!~Z~!~Z~!~ZRi2U!u~'!s>%U!s+$TO5O4!{Z$bQ3_O2g00Rmp,2nx!#9r0oQ3qQ3rQ!}^3!#}t'1Q1oO1S41O1S42O2!#3B+42!#}q142O2S43!#3M'44!s/%!#3J/42!#3J2!#3G/!se,!#3G$!#38q!#{{'2nxO2S45!#[r$nx!tG$O2S46!#3?<!sB%!#3?9!sC$!#3?=44!#EG$Q3wQ3pfVQ2BO1!#3B,!s%2cQ2HQ2d!#ns0!#o]$nO1S47O1S48O2S49!sJ047O2S4:!s^4hO1O2S4;Q2qO3O3O3Q2sO2S4<!t94!#p71mO2S4=!s]&!s[&>!s[&!s/+!sd+!tH3kO2S4?!sd1@!sd'@!sm3!s/,<!#q1+!s$1!#S;2!#SA/!#pv&4O2S4AO4S4B!#py6!s6%xf5!#qY+!#q%-!#So^!#h^$QO2S4C!#71&4DQ!#pgCTJS4E!tDU!#o_%@!#I\&!$'{-PO1S4F!$48%4GO2S4HO3S4IQ33Q!#l,'!t-H=!t-74!$,'/3[!$5L&O1S4J!s1,KO2S4LO3!#K[+!t}/28O1S4MO2S4NO3S4O!#qfK!vMX7Q33Q!t3+!sSA!vG&2!t`L!#OnV32!#Z>04P!#>8G!#u,&S4QO7S4R!#u3_!v4%!#>y+4S!u`D8!#vLb!vx/S4T!#]'\!uPA=!vL$x!x1c!#sS<8O6S4U!#^>-!sh:U!#CXR41O1!#BM+7!#s|-!#t&@!#B_,!#_J$J!s+$K!s+$L!s+$M!#B}/!s%2!#_M$5O2S4Vg00TnS4W!s;$[f2Q4G!#_s,[f3Q4KO2!sA&!}|$XO2O2Q!sX%3D!sJ&M!#sF$!sY'GO2f5!s9%}Q1>f6!sx%;f3Q1[f6f7O2S4Y!sZ-7f8O2S4ZQ1V!#t6'9O2S4[!t|&!s3$\Q1}Q4[Q1;f9!sP$!t/%4[f>!s0&\!sB%!#>%$!#s|7!s+G!#tHHOf0Q3J!$=++!#s`&!#s\&2nxf>p,3DNSp,3DPNp!#sf$3HPLp!#sl&Pp!#sl4i2V!#Cw&!#Dm$V!#Cw$!#D=$!#DO,!#F}~!#F}~!#F}O!s+$!#Fq%i2W!v8'!sn%W!s+$V!z#'g00UHS4]g00VTS4^!#D4$1!yi%!s5+!#d=,!#:{$6!#:g$_O1S4`O2S4aO2O2g00WfS4bQ2K!sb-!#^i%>Q4]f0!{;%0Q!sW%i2X1z!vG$Xf0Q1[Q1M!#H^%@O2S4c!$BQ?!s%84!s%Co!#<s&d!#=3+!s$ES4e!s,%fO2S4gg00XB!vI'6!uU+Q4g!vW&g!uW$S4h!v3$Y^g00[4S4ip,!$It$!{c%2nxp,2Zp!{=+L!#K'%!vr%j!#Jv,`!#Jv'4a!#Jk+k!s/'l!#Jn0`!#W:34m!#Jq0a!#W:14n!#LrH!#K@XJ!xD/oQ45!$J8+4c!$J,14p!$<T<Q1x!vw&q!#KY=q!#KY>q!$H:'B!#WT$4rQ1sfF!s3&sQ1hfJ!s3&tQ1WfN!s3&uQ3OfQ!s3&vQ3pfT!s3&wQ1BfW!s3&xQ4k!#9/&!#u&73Tf!#aK'O4S4y!#H2_!#iJ'3@O3S4z!#@E/!#X8H!s[&!#<V-_O1O3S4{!#X$NI!#;r,[f0f1O2!#::%!s7$1f2O2!z63!#9'%f0!#8[+3HPLO!#{2$4i2Y!#4k&!$Ga$Y!#4q,U!#5I,!#5a$!#5y$B!#7}~!#7}~!#7}N!s+$!#7q%!s+$Yp,2HxO:g00\HS4|!wS'}Q1}Q3W!#\Y%0Q26O1S4}O2S4~O2S50Q1}g00\bS51!#<o$0O2Q4|Q2Ig00^2S52Q3l!s]%53O1O1S54Q54!|`$^g00^US55Q54O1S56g00_7S57Q!#5@$g00`7S58Q4gO1!#Sy'4g00a;Q54f0O2S59O3S5:Q2^!$B?$a]S5;f0O1f1O3O2i2Z2bs!w;$ZO2O2O2S5<i2[1k!s:$[S5=!t~&KQ5=Q4|g00bZQ3l!#OS$5>Q!u7&9O1S5?O1S5@O2S5AQ5A!uq%cFS5B!u#$3RNGg00dNS5Cp,2fxp,1RQ58!#9|64!#9p9!s/'4FO1S5D!#9:/5E!s/'F!#9T15GO1S5H!vR&eOS5IO5S5JQ!tW&f0Q58Q2[!vA%fbp,1eQ1[!$2y&!x>$5KO2S5L!$_f04!tx-!s2$!tR'!tO3M!$`F3!s%$!tx5Nn!{Y'20000O1g00g?S5Op,1M!vK$[!$8w$4MO2S5!wK$Qg00hAQ47!sC%n!$\#-5RO2S5SO3S5TQ5I!#`1&2^Q5@g00i>S5Uf0g00j?S5VQ5>!#}'&4Q3!t_$W!tf%Xg00jbS5YO3S5ZO2!tY'!$[~$3t!$Zc'fO2S5[O2S5\O1S5]O3!t>+Q5Uf0Q!t4,!v&$25O1S5^O1S5_O1S5`Q!t2%a!t2%5KO1S5b!sl=5DO1S5c!s\&d!th&wp,4have!v$/eO1S5f!sp=!yj%g!sp&h!sp$p,1eO1O3Q52Q5>O1S5iQ!$XG&k>S5jf0Q2cQ5iQ5h!s/'!uV+QO1S5k!sv$!sB41!v}&lO1S5m!sJ0a!s/'d!s/'ZQ2GQ5iO1S5n!#]2/2g00lES5oO3S5p!uL,2f1O2Q5Up,1Rf!us$qO3S5r!#8j$i2\1qpB112\!~R%O2S5sO2i2]2R'!~W$]O2S5tf0!~V$<!#5>%!#Lg$!su$uQ1;f1!|$&v!#Fl$!#58&!sG$wQ4|Q!#4y'!#4/&Q!#4&%2O3O2!#3|+Q!t9$!t0+3O2S5x!#N\$4}!#Mk&!t,'4!#4?$!t&<5!t&2!sa-5!saB6!sa/!tc%!sa'7!saB9!sa/g00lep,1eQ5K!s4$mLS5yQ1>!s:+S5zg00mlS5{!s:-|O2Q5yQ5zQ5|!tM&zg00nHS5}Q2[Q2\Q2[!tU$!#6^%Q!#6Y,Q!#4~7f1Q5MQ!#3]4Q!~m,5s!u0&]O2i2^1b!s3$^S5~g00nfS60Q52f!sZ$2f1O1!|N'2f2O1f1f0O3!#9U'oDS61f3f2O2Q!s/$1O2O3S6!#?|%!vR&61!z`&!s/$0O2!sh%52f3O!sA%3!#F+%63Q62!sB&4O!t$%!sB&g00onf2!tO%f0!#>k/!s-%0i2_2b!uR%_i2`2b!$KB$`i2a1n!s1$aS64Q!uW463!|+$_!s+$`!s+$aS65f0Q5?!}z$?Q5G!#3-$66Q5HQ2>!xy$GO2!uX+Q5?Q66!uZ$!sV$HO2O3dO!#~m$?S67!}d'!su,g010RS68!s7%O2dO3Q5HO3S69Q4bQ5@Q66Q5@!xo=!#<E+f1!#8~$IO5S6:!y-15MO1S6;!xp'S6<!xs2!xn%Q64Q!uj2M!uj&=Q6;!uj'M!uj3=!uj+6;!uj2>!uj1MQ5YQ!ue&M!ue%6;O3S6?!ue'=!ueJQ66!uf-@!uf,f!{O;!{J&6Ag0115f>!$jX$6BQ5y!uE%!s9%3S6Cg011US6DQ6CO1O2S6E!sK,?!sK&FQ6DQ6FO1S6G!u#<!tg/!uR$!th6S6HO2S6If!|:&f@!t0&JQ5}Q2KQ1<!w=$0Q!#6aA3!#4?-S6KQ6Ii2b2Rk!{5$bi2c3Ho!s3%ci2d2H!s2%d!sY$[!#73'!v6$!#Ry&}O2O2S6L!#5l&!vS&M!tW?!u5&N!t[/Og011nS6Pg012OS6Qg013WS6R!#FW'14]S6Sp,1Rg015aS6TQ2!#tQ$KQ5P!s/&1^!s/'[Q1aQ4fO2S6U!s:%!#@$&!s3'bits!s@,ave!sa'<!s<'2nx!sT,yt!sG&p,1eQ2G!#P]$3O3O3S6V!#r~0S6Wg016>S6XO3g017ES6Yg018HS6ZO4S6[O3S6\g019LS6]g01:TS6^Q!$gE6!s%T48O1S6_O1S6`O1S6aO1S6bO1S6cO1S6dO1S6eO1S6fO1S6gO1S6hO1S6iO1S6jO1S6kO1S6lO1S6mO1S6nO1S6oO1S6pO1S6qO1S6rO1S6sO1S6tO1S6uO1S6v!y$$7Q!u?;!sL%wO1S6xO1S6yO1S6zO1S6{O1S6|O1S6}O1S6~O4S70Q2cQ!xv$;\S71g01<dS72g01=jQ6~!%,^$73Q4f!#Ev%!#[w%74O3S75Q72Q!t`&}O3S76O2S77!sz%Q6]Q!s`%2!#M8$g01?2S78Q1<O1O4S79!tK+@:S7:Q5og01ABS7;Q!sL&Q!sT-<!s}&71!tD$^Q!uV$7=!|;$!#ED%3S7>Q!tT%?!tT-!sJ$!tT&!sy/@!sy1~!sq2A!sq&B!sq,!sJ%!sq'!wJ%!vm$7CO1S7DO4S7E!s|'!u$5wO1S7F!t5&25O1S7GO3S7H!t8&I!u'-!sM$2k!t3&!t-%JO1S7KO4S7L!t&'!vU&B4S7Mg01BfS7N!t:$zO1S7OQ78Q4}O1O2S7PQ!sb%QQ2GQ6Q!u[%RO3S7SO3S7TO3S7UO3S7VO3S7WO3S7XO3S7YO3S7ZO3S7[O3S7\!#5h%5PQ2K!#41/2^Q56Q!#S-'Q58f1O1Q47O4Q59!#@=&!#4O%!#bF$!#6',!s-$XS7]g01CnS7^!sm+PQ47!#b5&nxp,3Cnx!tS%!#3E%K!t$%!#U@&3!sq'_!#a4/4jQ4lQ4mQ4n!#a@q4oQ!#`n<!ti,!ui&S7!$Kq=7!$Kq>7!$Kq+4rQ1sQ4sQ1hQ4tQ1WQ4uQ3OQ4vQ3pQ4wQ4kQ4xQ1BQ2!$9e@!#tZ@g01E8S7a!#zW+!#^r@S7b!wU+f0!wR%1!s>$cf0!uv%!s\%4S7d!#[%%B!#^;~!#^;~!#^;~212Yg01E_S7e!#>3%?Q13Q3tQ4}g01F?S7fQ47O1S7gO2S7hO2S7iO2S7jg01F_S7k!s^%7ig01GBS7lQ1}Q!$4v,!sT%mO2S7n!sA2!t:-!#P{$7oO2S7pO2S7qO2S7rg01GmS7sQ45Q7m!s+$qg01HVS7tQ45Q45Q2>p-0Q45O2O3g01I<S7uQ!#`O%;!y6$i2e1x!wD$e!s9%Q2Kg01IaS7vQ1;!wX%O1i2f1y!sM$f!sS%S7w!|_,!#G8$!yr%2Q7iQ7pg01J?S7!~x%!#{:1?!tH$!tC&!s19!sJ$!s%$>!t_%JeS7y!tm+KHS7zQ1!yG&O4O2i2g1m!sc$g!s+$aS7{Q13Q13!#H}%13O2S7|Q7hQ7oQ!tg83t!tgE!sJ$!tg+Q!tb'Q7zQ3t!t],!tX1}!x3%!sZ&!x<%~Q7g!y^%KlS80g01LQS81!t\,7fQ7f!tT:81!tN'ff0O1!t>&eS82Q47Q4}Q7~O<S83OBOBO<O6S84!#7-~!#7-,!#sm$!zj$85!#sm+7o!#Gr'7pO!#sm&86!s/'7!#sm/7o!#sm388!#sm/!sk,!#sm%89!#8Q@7r!#8?=r!#8?>r!#8?-86Q2DQ1sQ2EQ1hQ2FQ1WQ4vQ3OQ4wQ3pQ4xQ4kfZ!#qj$8:!$>r9!$<v1?Q2r!$<`%!sB3!$=1%lO2S8;!s:1iO2S8<Q2qO3S8=!sf+!$<y&S8>O3S8?!$<s?5!$<s%3O2S8@!%-k52!s6'w!%/K-O4O4S8A!#sgB!$<;CQ!$5dD!$57D!$4@^!$3097O6S8BO7S8C!$33q5?O3S8D!$313S8E!$3+_!$2~6!#b2$4O2S8F!#R5$!#],$S8G!#cK$1[f3f4O2O2S8H!#vO'4f5O2S8I!$Og$8JQ4V!sd$;!$3q&8Kf9!$1[%VQ1;f5!$'L+29O1S8LO2S8M!$1nG!$1VBOS8N!$bq%!$1S6nxf?!$1B1!$1=$O;S8O!v\$4i2h!#x;%!vt&!%AK$!#A+4!$1@4!#A+~!#A+~!#A+ai2i!vP'!tR%!$g%$hO4O3O6O8Q1[Q5P!#XR$8Pg01M0S8QQ5PO1S8RO6!#KYAQ1[g01MQS8SQ6[Q6vO2S8T!su&UO1S8V!#Kx9Q!sX&~O2S8W!#L%-eQ!#Y:'Q6[Q70O4eS8XQ6PQ6QQ6\Q77Q7[!#MN0!$;p%Q4cQ7!|4$Y!$2e$>!uV&4}O2S8ZQ4g!{1%012XS8[g01NUS8\!$0=,NFQ8!$0E$Q5PQ8Zp,3AmP!s+$N!#Lo~!#LoJ!~[$!t~%!$SR$8]!#E?+!s6$^O2S8_!#;j<!sB%!#;j9!sC$!#M'V!s%%!$-L<8@O4S8!$r3x!%8:$!%9:'8a!$/6A@Q2U!$/<,=O3S8b!#7n'S8!$rP+8c!#7qN!#7V,}Q1>!$-_&!#7F%0f!#tV&8d!sG&1f!s5$eQ1;f2!$/$$3O2S8f!#6o/!#6W1!$/0&!%5P$P!$'[$4S8g!te$4S8!#5k:!#Oq~!#Oq~!#Oqs!}~~!}~M>!#3s$5PO2S8i!}e>i!}e?i!#Wj~!#Wj6!${'/4NO3S8j!#WsG!{}$>f0!{q$!$+$$8k!{L$12Hf0!v+$!#Wu'8l!wp%!x&-!{&~!{&~!{&|S8m!{,~!{,NQ8Z!$1F'8L!#56$n!{5>n!{5?n!{5~!{56!{/%8j!$^W%!#>d$oO3S8p!%'S5!#G3$q!$Ut'!{VGQ1[Q8k!t$&r!{b%!vD%!{_:s!xM%!x_-!{_~!{_~!{_~tO<Q8PQ!#Eu$!#D$&!#D}$73O2S8u!#D3%vQ8U!#D4'8T!wL&w!s4$u!#vi$8xO2!#EI47O4eS8y!#EI,9Q7Zf0!#G4B8xO1S8z!#o:&!#Fv=!#pG&2S8{O3S8|!#F~<9!t[$}!t[-<Q7Y!#^J&<O2S8~!t1&8{Q8{O3!sh3<O4eS90!sh-?Q7X!#Gh86U!$8},91!#Gm&!~C$!sC$<O2S92!#Gm,93!sp&6U!sp,91Q5P!sa'f0O2S94!sX,5!#ma~!#maO!#|e%!yF$96Q91O3S97!#4m<!sB%!#4m9!sC$!#4m~!#4m7!#4N'74O2O3S98Q7a!$lb&!sH1!{Y$99O3S9:!$mr,!x[&;O3S9<!#53K!v^'f0!tH$!vh$[f0!t3&=!t$,!#nu&f0Q1a!#5@'9>!~-%!~@-!#5@V1!#5@M1!#5@M1!#E}~!#E}I97Q!$^#$96!|h+f0!|g-Q6U!}?/?Q8\p,1SQ4K!#<~&Q1^!#Q~,S!#Q~~!#Q~XS!&&v$9@!%2u$!%~=$SQ4KO2S9AO2O2S9B!}F>B!}F?B!}Ft!#QV]!%CG&S9C!~5Be!#QV/4LO3S9!#bF+!#?]E}!#H8,1]O2S9EO2S9FQ1;Q9E!}]&!w$$G!#?q01S!}V,H!zD%!zV-!}V~!}V~!}V|S9IQ8mQ8tO<Q91f0O!st%?Q92Q8QQ6UO1S9JO6!#@;;=O2S9!#7%/L!#@@'!#@5$9!#=x%9M!#@56?O4eS9N!#=n,@Q7W!#<|0!$,$D!#@;0S9OQ!$:G-!#3b&Pg01P0S9Q!sd&!}\&Q1^p,2ZS!#3Y~!#3YKL!#3-<!sB%!#3-9!sC$!#3-Q!%>z\!#\L+3U!%<~HS9R!t=&3gQ5u!#[_3OS9SQ!%N['9!zi%!#[F~!#[F~!#[F~!#[F~!#[FR!$D|$KO2S9U!#:~=U!#:~>U!#:~V!%ObcQ4L!#DSA!th$!s1$4S9!$gc&B!zM~!zM~!zM~!zM'!zA/!$ux|!#ZfB9A!$uN$9W!zM>W!zM?W!zMM1B!$&>$!#6E\!%M:I9DQ33Q!$smP!#|p&3~!#|6%1!%0>$!$s`7OQ!%LI&S9X!x?%!xQ-!{Q~!{Q~!{Q}9IO:Q92Q9J!#yRD9MO1S9Y!#YD2!#Xz>@O4eS9Z!#AH,BQ7V!#X855Rf!#X$-!#v>%<O2S9[!#Mi-\!$FY1!sd'!#NC$!#Wz-]!%2m$!#Ck&x!#Ne'!$nk'GO2S9^p,1P!#LE$!$G7~!$G7:!&,'>!%J1:o!$3_$9`!$4G9!sP+4=Q4;O3S9a!$413!%IxD!$3b&6!$3b-!%I}>!$43/S9bO!%J$C!%Hy\!%J?$4FO2S9cQ4CO3S9d!%EkS9c!#y[+9e!%Env9c!%En/!$4>F9d!tc-f!%DOb2UQ!%MX+9g!uZw!%E]%!&=''9hQ!%CQ/!$8HT:O7S9i!%E;]!&;3-!y{^{Q!#_j$j!ypN!sa%4OQ8oO3S9k!xn0O7S9l!%ESqB012P!s+$!&9Y?!#5]$8I!#<,%MO2S9m!$9O'1!#5d%n!$9j%9o!#W[%5!$%i+!&9u%3E!sA%!&9T&9p!$9i&3Hf;!s0+=!%F='1[f6!#SZ+Q1[f7!tN&q!#l{'9qQ4}O2f6O!%E$L!%DnI!s+$!&:2+3JQ3KQ22!$:L+!$:[&!%E$-Dp!&9\/bp!%Dn,?!wi$!$mV$!%1e~!%1e4B!#Wt$[Q8Q!$V+%!#Ws7W!#Wh-r!#Wh18W!#<E%s!#Wh6BO4eS9t!#=F,EQ7U!#<b2!#>e,9O!$]N1!&^D$!$]P49uQ!$]K'!sp&!#?,$!sY&!s,+3Cby!t?'!$ij%!$]X'!s6$!$]Z,9v!$]Z~!$]ZQ!u=/O3S9w!#I,=w!#I,>w!#PTU7bQ!$\3$!tM%!#ak'x!yQ-!#G$~!#G$~!#G$~YQ7!wz'!$Zv/7!$k`'O1S9yO2S9zO2S9{O2S9|Q7k!s['9{Q!$\&$!&fu/!sN%}O2S9~!sC4!t6/!}`,:0O2S:!s0$2O2S:3Q7sQ24Q9!sd$:2Q7t!y+$4!$\%%24O2O3Q!$[|2!w-$eQ1;Q7w!zR1!$[Q&!y8%2Q9{Q:1Q!$[N^!$Zf'7|Q9zQ:0!$Z[_!$Z&'7~Q9y!v8'Q80Q!$YrK2!$n<'!sd'!#}+%!w+,4O<!$Yq':!#{>~!$Ye$!xD%6!$Ye+:!%R,$!s1$1!#;2&S:7!s/'8!$Ye/:0!$Ye3:9!$Ye/!sk,pB1!sF$:!#4hL:3!#4R<!sB%!#4R9!sC$!#4R-2DQ:7!$Yq@Q!$Yj5!$E67!#KW63!$EG$:;f3!#K,+f1Q3TO4S:<!%n2`!&_x$S!s2$;O!%d~':=!#EYCU!#Hnb!%oS'5lO2S:>!tJ+?!$Y0s5O6S:@O7S:A!$Y0r3!%e8/S:B!#F\W!$Xw01;f0!wU$S:CQ5uQ!$Xw%;!$Y/&:Df6!#ED$8FQ1;f4!%|+&}O2!#DtA!#Dh6OS:E!$Wt1S!#?W&9f:!$Wr$SO8S:!#9_$!#D-$!$WV~!$WV~!$WV~!$WV/!s+$!$WJ2!#F@1!#\eBsO1S:G!$7'FDO2!$Vx>EO4eS:H!$6x0TQ!$6H/IQ7S!$6H81^Q7GO2S:I!#]A/Q1^!#Gx$:J!#]?,:K!%51&^!sk,:I!#]=3:L!%i2$!$6e&^!&0x$!s2$A!sT$O2S:M!#Fe~!#Fe8Q!#7H8!%\iD!#SvV!#Z,$!#XuI!#gh%!%{%+S:N!#UDe3e!$6u&!xS$OO3S:P!#UOM!#UA$!&IM+7S:Q!%^CO!xp&n!yt'9GQ9m!xn%R!zD,3h!to&SQ4X!#SF'4XQ4}O2Q3hO!$Vh7!$Em%p,1SfD!%^i&!s+$!#Qx~!#Qx::JQ8QQ1^O1S:T!$&n=FO2S:U!uf&V!#R#1:!$@J%:W!#R#6I!~I$!$bC-LQ7R!}J1!$&iEk!%0k81!#R@6:Y!#R@+!t1$k!&i7%ep,4C100!#R4&1!#R1-1!#R--:Z!#R-~!#R-Q!u2%O3S:[!#DT=[!#DT>[!#R$^1!#Q}+:\!yV-!#Q}~!#Q}~!#Q}~!#Q}$1!#Qz4kO1S:]O2S:^O2S:_O2S:`Q7!zY$Q:_!#Qr%1>!&Cj$eO2S:a!&q^$eQ!sT%bO2S:cQ1}Q!s@,!t40!}T$dO2S:!se$fO2S:gQ7sQ:aQ:b!s+$fQ7t!s/$a!#Qs%:a!#QsE!z?%!#Qm&1eO2Q:_Q:e!#Qjk:^Q:d!#Qjk:]Q7G!#QeRkQ7G!%+_&GO2!#QS-h!#QS~!#QS$!w|$i!#QS,d!#QS+e!#QS+j!s/'k!#QS0d!#QS4l!#QS0e!#QS2m!#QSMg!#3}=g!#3}>g!#QS5j!#QSFQ2!&PLm!#>l@;!#A$/S:nQ3C!&4nv28!&4n1!$EEI!#Y&&f0O2S:o!$EW%7O2S:p!#N5$!%d^&!#N5%M!#N51!$EX&ep,2H!xv$!#7q$q!s/$!#MO~!#MO~!#MO~!#MOD:JQ:T!#MHD:WO1S:r!#@M9!#B<&KO2S:s!#MF>LO4eS:!#l|-!%LL'f8Q1>Q:s!ss'PO2S:u!si5QO4eg01QES:v!sk%O2S:wO6!s$9g01QfS:x!si-!%NI%0Q7\O3O4S:yeQ:yg01RmS:z!tg&!sK&Q!s/'!%O$'I!%P>3!%PP'!%Q0&!%Q`+?!sS4!%SL%Q!%S~'70!%OF+O3S:{!%Y,0!s;%|O3S:}f0O4Q!uA0:}O4S:~eQ:~Q3ZQ!%o@&!%y%$!%pT'RO1S;0Q5YO3O2S;1Q5Q!%r>0!sV24Q5lO1O1S;2!s[+3Q58Q4fO1O3S;4!scA^!sc%5!sc+6Q58Q1^!sc%7!sc=5WO1S;8!s^+9Q58Q6U!s^%:!s^5ZO2S;;Q58!'So&!sO$<!sO5aO2S;=!sO%bits!sO%>!sO5dO2S;?!sx&ave!sO%@Q1EO2S;AO2S;BO2S;CO2S;DO2S;EO2p,3H23Q3ZQ;4Q;E!s5$5!s5$7Q;Dp,3H19!s5$:Q;C!s5$!sS%<Q;B!sS$7!s5$>Q;A!sD$8!s5$@Q1!sq%1Q5Y!%<5$!s$'S;F!u1,;1Q58Q8TO1!xC/!ww%!$gq'4fO1S;GO2!sL2!w`$:U!s<2!w>$9K!s<2;!sx,6^Q6yO1S;H!sx4=!tF-O!sD4?!sj1{O1S;I!sL'E!#8?$!s$'S;JeQ;Jeg01T;S;KQ6[!wk$2cg01UCS;L!%IW$UcS;MO2S;Ng01VkS;OQ2KQ;MQ;0Q6vO4Q2cQ;NQ!s=,2Q;G!s=65Q7F!s=68Q7=!s=55XQ;H!s=6`Q7O!s=6cQ;IO4Q2GQ;NO!&XJ1S;PO3S;QeS;RQ;QQ3Z!#;w&<!$~;$;SQ1;Q5P!&@O2!}\'TO1S;UO2S;VO2S;WO2S;X!sj$}Q1`!$^u%4!{j$YO2S;Z!sB'!t1$6!s`$[Q1;Q6U!sM&\O2S;]!sM'!']R-3!w0$^O2S;_!sF'!']<,!#=g$;`O2S;a!t5/!|^'2S;b!su&aveQ1rO2S;cO2S;!%-q$!%R60!uF$!s[$f!y[$=!sJ&!#JW,0Q27O1S;gO2S;hO2S;i!}d&jO2S;kO2S;lO2S;mO2S;nO2S;oO2S;pO2S;q!|x$SQ;W!#S,~!#S,J;S!#Ev<!sB%!#Ev9!sC$!$WE~!$WE9!#nJE!%+&'S;r!$H%P!'#k&9!x#$s!#\q3!&NF&2NF!$/n%!#\t%S;t!#A$,!#U3~!#U3~!#U3~YS;u!#Np%!#3>$v!#Np+;U!#Np';!'p{+;w!s/'x!#Np/;U!#Np3;y!#Np/;!'p{2;z!|z~!|zM!$Qz=;!$Qz>;W!#\qU8:Q;w!$R$~!}$$8j!#Nj2;T!#Nj-!$R8R;Q9m!x-3!&wm32NFO2!}<0S;{!s}$4S;|!s/$!%>m~!%>m~!%>m~!%>m/!s+$!#NY'S;}Q3ZQ;ZQ;pQ3ZQ1`Q;!$bp~!$bpL!'<be!|BM!'8Q%!#7l~!#7l~!#7l~!#7l'~!$aP~!$aPJ;Y!#6I=Y!#6I>Y!$aE~!$aEY!$|J$!$aE\;Q3h!$a>C<!s/%!{B~!{B~!{B~!{B,O4S<1Q3ZQ;]Q;o!s/$[Q;\!#>y~!#>yK!#tl=;!#tl>;[!#Hu~!#Hu2!#fn;3bO7S<2!#I<N9:!#I<&<3!$z0I<4!u1&1}Q3Wf1O2S<!'aY$!'J6%4fO2S<6O2S<7!|:5S<8f0Q3_Q1afw!$#F/!|Cc!%7v~!%7v~!%7vF!|+~!|+L\!|+>\!|+?\!|+~!|+K!'B>H|!$0a+<9!|VI9:!#9M/S<:!|VK;!|V+!'Ac&3^O2O2S<<Q1;Q<6!#9d9S<=f0Q1b!|P~!|P~!|P~!|P?O4S<>Q3ZQ;_Q;nQ3ZQ1~Q;^!#HL~!#HLK~!#HL=~!#HL>~!#HLVVQ!'dZ0holdfCp!'dZ-S<!$bX$!$/l~!$/l~!$/l~!$/l&!y'0!y[F!#78v^!#78=^!#78>^!yOBpQ4v!yI$!#Hn&3!&#A4!&,y1pQ!&,U6<@!$SxE4Q4AO4S<A!+5Y/!sX18@!+5v2!$xP+!#8bB!$R@D!$TcF!$SB$^O2S<B!#8;%!s}`<BQ!&zw116!vR%C!t,J!$TFS6O6S<DO7S<E!#DSI!uq$!t_+!&,|%<F!$sUY!y[4!&hu$1!'9V%f4Q!+#?$}Q:D!+,l&4!'~20!s+5!$qS<OS<G!$So-Q1f!#5J->fBfy!#5N$!&}V$!#<3h!#Nz~!#Nz~!#NzIHQ3ZQ;aQ;mQ3ZQ1eQ;`!#<3~!#<3K!'}ce!#<3]bitsf>!#<31I!vT%!vf-!#]~~!#]~~!#]~z<J!#LH~!#LHK!#d,=;!#d,>;`!#LHW!#5\/!#;h98@!$hM6<K!$hMC}!#9+Y:@Q3<O7S<L!sgC!#93P!+A?'!#91$M!$f&UB012P!vV31;!&/=$S<NQ1}f4Q1>f!+97$O2S<O!x0$;!&{U&<Pf6O2S<Q!&{\$17!#9H0S<R!#9E?!%'`%!~O$Q3Lp!+>+'!~V%=p!+=u'O!|B%4S<!{g%!#9C~!#9C~!#9C~!#9C'Q3ZQ;dQ;l!s/$bQ;c!~l~!~lM!+X,=;!+X,>;b!#9@U9RQ9Sf0Q;c!$/`%p,3Hhv!$%%'<!vX%!#NH~!#NH~!#NH~!#NH&!yJ~!yJLc!yJ>c!yJ?c!#^Z~!#^Zo!#Ko-o!$#d,S<!%Ay-<U!#pgO!'xw,rO2S<!'[4$f1!+qa2!$$+3!$9'%!|C:!y7%!#6{~!#6{~!#6{~!#6{0fQ;kQ3ZQ45Q;e!|W~!|WL45!|W=!sB%!|W:!sC$!#Bia!#Bl<!#WP+!&]v?4A!&]v2!$tqCD!#C5Y4PQ<D!#UyD!&]mD!&]3-U!#U7&X!#U7[B!#C26!#U@%}Q8Gf5O2!%&?%:Df8O2S<YQ8F!#U6X!#Bu$S<Z!#Bx$8^!%&0+!&Zz,>p!%GH&!&Zt%:S<[!uC$!#UG~!#UG~!#UG~!#UG/S<!#}/U!~n/!#3$$!#<Mc!#U3=;!#U3>;!#U37fK!&jx$<]!~{Q!~~1!&i0f!~;:8BQ4QO7S<^!~>DS!#a[\4UO7S<_!~],y!~]'`!%UE_!~c=2K!~Y%f6Q8HO2S<aQ8J!~i&9O2S<b!%5u%V!#a$YL!~v1c!~v&]p!&fv:!~z'!&fv&SO;S<!'$_$!~{A!|Y%!#?&~!#?&~!#?&m2=Q;j!s/$!#_5$!%#;~!%#;I4!#34<!sB%!#349!sC$!#H[Y!s%%!#Ha1!%CtD!%BuD!#n{D!%A[-UO8S<e!%@`c3W!#=G%<Pf5O2S<fQ5x!}BLOS<g!%@/<!#dT%7S<!,2v%!yd%!yv-!#R?~!#R?~!#R?~!#R?~!#R?E2<!|b><!|b?<!|b~!|b9!%L{D!|bP:=O8S<i!|bd:CQ5xQ<f!#ba$2;O2S<j!|bOk!|b;8!|b-!&cD$!#tx~!#tx~!#tx~!#tx1Q3ZQ;iQ1EQ3ZQ:aQ;h!|v~!|vL:a!|v=!sB%!|v:!sC$!#\7~!#\7E:nQ3bO!+r80!#[ROQ:o!'jX$u!#[A8!'f?$17O2!%'t+!#[:'m!xH%!xZ-!#dW~!#dW~!#dW~!#dW~!#dWFh!#O0=h!#O0>h!#dW~!#dWK!%5P/!$2TFSQ2KQ;g!%`9'!#dLT!%4s$;f1!sm$!|#8!#tA&!{v0n!xd%!xv-!#8R~!#8R~!#8R|!%%v+S<o!%%}+!zR$!$z>%g01WKS<pQ6[Q6uO2S<q!$on$<qQ;!+Da'!sT'Q!sO&wO2S<r!sO&r!+=f%!sO7xO2S<s!sO&s!sO>yO2S<t!sO&tQ3M!sO;zO2S<u!sO&u!#{X%!sO7{O2S<v!sO&vQ1r!sO;}O2S<w!sO&w!+GO,!sO27CO2S<x!sO&x!%hp$!sO8JO2S<y!sO&y!|-%2!%'n3O2O2S<zeQ<zeg01XOS<{!%6f%;L!%F:$O2S<|Q;O!%FH%6uQ;VO4S<}Q2cQ!s@0wQ4aO4S<~!s@4x!s@%=0!s@4yQ3MO4S=1!s@4zQ17O4S=2!s@4{Q1rO4S=3!s@4}Q1V!%+0$!s=/7CQ2;O4S=!s@5JQ;gO4S=5Q2GQ<|O1S=6!%+H%=7!%+W/=8O2S=9eQ=9Q5YQ1EeQ1EeS=:g01YXS=;Q6[Q=6O2S=<eS==Q=<Q3Zg01ZaS=>!%8F,;Og01[iS=?Q2[Q76Q5oO4S=@O4S=AQ1}Q!sT2Q!sO&5!sO&BO4S=C!sO>>!sO&DO4S=E!sO>A!sO&FO4S=G!sO>H!sO&HO4S=I!sO>6Q2\O4S=JO4S=K!%+:$=LO2S=MO2S=NO2S=OO2!%e%/!+8m%>Q8ZQ8!sM$PO2S=QpB012XS=RQ!%+V$=PQ;u!#<O~8Q13!&~E$=S!$}&+8LO!$}&&8!,@m+=T!s/'U!$}&/8L!$}&3=V!$}&/!sk/WpB1!sI$X!#=uL=P!#=u<!sB%!#=u9!sC$!#=u-2DQ=T!%wLN!$|'|pQ33Q!'MD'S=Y!$liS!&8G$m!%d#$!y]%Z!#=_4Q!${e'=!#n]$!%K@~!%K@~!%K@~!%K@;S=\O4!%ev'!#9g'!%e`,!'Os$S=]eg01\oS=^Q6[Q76O2eQ2[p-0g01^4S=_!#37%=@O3S=`g01^QS=a!#3Z+g01_US=b!sN0cO4Q!sx%=cO2!+1f,101eQ=AeQ3ZQ=CQ=OQ3Z!tk&4gO2S=d!tn$Y!y/&!#|u~!#|uK=d!}~>d!}~?d!#Hu~!#HuH!$eE@9!$nu/!#Qg0!$o&K=f!#Qj+1>Q4fQ9=O!+5j$!$nr7=gf0Q4hQ4c!$nr~!$nr~!$nr~!$nr~!$nr7=SQ=UQ=VQ!#:zO!#y{==!#y{>=e!#:z~!#:z8!#Qw;<:!#QwJ98!#;>/!|$Kh!#Qr-1;Q9=!#LC'!&N>%74!#;L%!|77if0!|`&!#5s$jQ4cfz!|B0!#;]h!|H~!|H~!|HH!s+$!%8D'!#;R,x!#;R%v!#;R%e!#:P%75!#;J'Q!#;E+BO3S=kQ!#;@-Q!#;;+!sD$l!#;;+l!#;;5C!#;;$EQ=N!&~Y/!#G|'91!#;<%m!%`i%XS=nQ!%'Z$=!'JD~!'JDK!%'Z~!%'Z3Q<4Q!%$m,y!#8y~!#8y~!#8y~!#8y~!#8ykm!#8y=m!#8y>m!#8y~!#8y7!%$6K<!#8]Wo!tg&<<!#Lu%<!&^`-!#8T:pf!%$/&|!#8I~!#8I~!#8I~!#8IK!&uE&!#8Q'9M!#8Q$9L!#8Q2>!#8Q6DO3S=q!#8Q:!sD$r!#8Q+r!#8Q5E!#8Q$GQ=M!&_B1!#8S'5R!#8S%s!#8S+t!$Jt%=sQ<\!~=~!~=Ys!~=>s!~=?s!~=^!$%L0!$?4v!$>mf!$>N,!#3U@j!#3U1O8O8S=u!$>x~Q!$>n$<b!#Ea%4!#48:!s+5!$&q6!$>q6=v!$>qC!'~i2SO;S=w!uZ$!&N$~!&N$~!&N$~!&N$C!&Mz2!#5B+s!#5B%r!#5B2A!#5B6FO3S=x!#5B:!sD$y!#5B+y!#5B5G!#5B$IQ=L!&B]/!#5@':I!#5@%z!#5@+{Q!%Z$$=zQ;~!#5@~!#5@Wz!#5@=z!#5@>z!#fN~!#fN_!&LY$!#@WQ!#fK/:S!#@G9!%T6+=!%c#@!~%~!~%~!~%~!~%&!&2T&!}z+:W!}z%:V!}z3H!}z7HO3S=}!}z;!sD$~!}z,~!}z6I!}z%KQ1E!#rg2=Q!tf,4}O2S>!&J_$[g01`2S>1!&4F+f0O1g01a2Q1wQ4}Q1<O2O1S>2O4Q2\O!,D<%!~_$>3!~_$}!#sL$O2S>4Q1}Q!t&'Q!s}-Q!+3W$2\O3S>5O2S>6!#37~!#37V>!$MR=>!$MR>>4!#37ZQ!#^`oaQ3y!&@'D;rQ=Y!&?IK3fQ3}!$%?$;sQ=Z!#3A0!&WW'3HNFO!sf%4S>!|w%!#L_~!#L_~!#L_~!#L_;Q3ZQ>0Q>!'qZ~!'qZK>0!{p>0!{p?0!#\#U!{g3!'RyR33Q8o!%C}'!{:9!th$!s1$4S>8!wE-!#]&\!#:x~!#:x~!#:xEg01aRS>9!#7d'PQ47Q;uQ=\Q7lg01baS>:!&}\'47O2S>;Q1!&KU'!#9Z%<Q7u!$2/%>:Q7fQ1>g01c;!&~>3:4!+Y,->=!{k~!{kM!$UM=>!$UM>><!{k~!{k8!&Q]$!{kF<!{k,!'xVh!{k~!{k~!{kHS>?O4Q5@!#Ao%5P!,,1$f0O2S>@!$4&$>@Q!+Kp$7gO2S>!'v7$>Bp,2WNf1g01c]!se31O2S>CO2S>D!sh$CQ>AO2S>E!#<S$!s<+8Z!ss%FQ7sQ>DQ>E!sB,!tB%!&]:,4}O1S>GO2S>HO2Q7vQ>DO1!&`G?!tH$C!&]k%>CO2Q>AQ>H!&`D9[!&`DE[!sV'!+eo31[!xM%!+eo2Q5P!u?$!,1E$PO2Q7gQ>GQ83!&_D$f0O4S>IQ>F!~o~!~oL!x72!w4$J!xv&JQ9^O2O2!#39<!sd2LO2S>K!sd&K!sd-!#3[9!se2QO2S>!$;G%>L!se,!#3}S!wx%!#4'1!&y5D!$-=V8jQ!+OW/>M!sVA!+OW$8p!#RK&!#FXC!swI!'}x+H!&_XM!s+$IS>N!{x'!wV$8k!'MO+8!$Jb+>Q9mf!s3$;f2Q9nO!&x<7S>Of0!x>&\!&8=%fZ!#v6~!#v6~!#v6~!#v66i2j3Hx!wp%jO2i2k3Hx!#4:$!,UW$eO8O4!$;]0=]Q!#QU88VQ!#R>/e!#T5076O4!#T_4JO3S>P!#T_:!sD$Q!#T_'>Q!#T_5Ke!&W+1g01dDS>!&`&-!$OW$!s{$O2S>SQ=@Q2cQ>SQ=B!s/'D!s/'F!s/'H!s/'JQ2GQ>S!&R}0S>TO4S>UeS>VQ>UQ6PQ;L!s%$MQ2KO2S>WQ81O2S>XQ>XQ;LQ!s7$p-0f0!sM+p-0f1g01eMS>Y!,>e%;OQ5@Q81!+bB$!&W:$f1O!,GO$1f!+xw%l1s!y`$12f!#>#$12l12[!s:&;!s:'f12!/;y$;S>ZQ;O!tS%Q;O!tN%!,64$O4Q47O4S>!vH$>XQ!s/+!sW573Q4fO4!'3i+S>\!sS==!t+%!sS-]!sS<6~!sS4^!t$=F!sS&kO4S>_!wg$XO1S>`O3S>aO3S>bO3S>cO3S>dO3S>e!#Zm/!w47f0!,3'%!#Z:+fg01fRS>g!,EJ&PQ4}!#IA%7gp,2Rn!#=A&gO2S>hQ>?!#<U~!#<US!+;w,!#AC&!+Yg=>!+Yg>>!+Ygt!#;H\!+Yp,!$N:E!#;E-!#ZNE1>Q8kQ8k!vY&r!#:5%!#ZM/!''7'>!&D<h!#9\~!#9\~!#9\EO:!#96'!},5!+p4%O2S>keQ!s&&S>lQ6PQ>XQ>ZQ>[Q>dQ!s80\Q>cQ!}K+1[Q1m!&7\$>m!s4$wQ1{Q1mO2!'R,,>nQ4g!#S;'9yp,4Rpsh!}u&9yO2S>o!}r~!}rM!#UX+!u4-p!}l>p!}l?p!#SO~!#SO<9;!#SOCp!#SO+!&{p$!#SO~!#SO~!#SO~!#SO'rg01g]S>s!/Ke+>tQ6DQ!+QC%!,V#%>uO1S>vQ!':8&PQ1[Q!-Vj$!{w$7e!sf-wO!,_5'S>xg01h>S>y!sG-zQ1A!#5h%1<Q>!$l2%>w!sE$!$`y'>{g01heS>|!sa-!%iu$!td$2S>~!sl$!s7$!sl%>!sl$<!sl-?0g01iLS?1!sl,?2Q>u!uX'm!uX$!sT'3g01j2S?4!sT-5!sT,>wp,1P!sU,6Q1m!s>%!s+$s!&l6%!s]$7Q!vO,!s<$!vP'4c!vP&!sR,8!vQ-?9Q>y!sC/:!vM0?8O2S?;Q1;Q?8!vP1?<Q>|!s`/=Q!vA/?8!vA%?8!vA2>Q?1!s]/?!ug,4c!v=0@Q?4!sP/A!sP,?8!$%c$!sR+BQ4c!s?%!v:%!/Os'?C!v8+!s:$!y`+{!v6$!sN,D!v4/EQ>y!sA,F!v21D!yY%?D!v/2GQ>|!s[,H!v,1D!v,&D!v,2IQ?1!s[,J!yB-{!v'0KQ?4!sN,L!v%-DQ1y!sN,MQ1{!s=&!v#&!/X3%?N!v#-^!v#-a!v#&!sN'O!v#/P!v#$!sA'Q!v#1O!v#&O!v#2R!v#$!s['S!v#1O!v#&O!v#2T!v#$!s['U!v#-a!v#0V!v#$!sN'W!v#-OQ1^!sN,XQ1a!s=&!|<&!/^T&?Y!|;-1S!v%-N!#3d&!sP'Z!v&/[!|9$!sB+\!v'1Z!v'&Z!v'2]!|5$!s\+^!v+1Z!v+&Z!v+2_!|4$!s\+`!v,-N!v,0a!|3$!sO+b!v--Zp,1S!sP,cQ1N!s>%!#3+$!#H>71[fO!#?n$?dQ1[fH!s3&eO2S?f!sH%Q?e!#?S$?g!s4$d!#@?$fAfO!#@=-!s$%S?h!#^KB1[fT!t5&iQ1[fM!s3&jO2S?k!tB'j!tB&l!s4$i!tB&FfT!tB7m!#_%C1[fY!t6&nQ1[fR!s3&oO2S?p!tC'o!tC&q!s4$n!tC&KfY!tC7!,E7'fDQ2>Q2?Q!/YL%!x~$Q1AeS?sO1S?t!yM+f?O2S?uQ1;f?!sN&S?vfLQ!sO%w!sO,G!yu$fG!sL+xfT!sL&!/\E+!wG%;f!}G'S?zf\!sL&{!sL,W!sL%W!sL+|fd!sL&!%$6+f_O2S?~Q1;f_!sO'@0!#E4/;vQ;xQ;yQ;z!#E@0!#E4,!#EL-!#E:/!#E4-!#E-+!/A'>!s%,!+:`1=!s/&!,H#'4?!s/%g01jXS@1!s1%kA!s-&bS@2!#El&@3Q2pO3S@4!sk'<g01l@S@5!sT%liS@!+f?$}O2!+<:$@7O3S@8!#Y=&!+<E89!+<x6!s/$!t^$Q@3Q8;O3!sL';Q!s|%9!s|2!#FE$O!+<q;!s+/uQ2Kf:O2S@:!&C0/:!&C<0!sS%xf:!sX&8O2S@;O4!&Cw32wf:Q2vO4!+=O+!%kt%!sa'9O2S@<!%knH!#}VE!&Cg%WO2S@!/Kq'@>!$H?B!$//:!&B`8<O6S@?!t]B!/R7$7O2S@!#gT$!-{U&S@A!&EKE!s=8g01mRS@B!v<U3mQ7aQ2T!#UZ&6S@C!$>$Gg01n6S@DQ!'d#+4Q<BO3S@E!+:M$@F!+sv,!-t5'=O3S@GQ@@!&{#/!wLX!xeL16O2S@H!w-+I!saA@H!w^0!w[[Q!vhJQ9c!vG7@O3S@JQ@!#mZ,8S@K!vJ~!vJ%\O2S@!+Zg&S@M!{S;=O6S@N!v;~!v;%34!v;62{O3S@OQ@L!y\~!tL&!+Hn-!x6D2UQ@EO!#sUJ!stA:Q!-k%-99O3S@P!w^+!'nJG@P!}A&R!sr,9:!sC'!}r%=!vl$!sN$!'|l0@SO!-c#pNi2m4__x!-]S$mi2n4__x!#WT$ni2o5__x1!#po$o!s+$!$Vp?!s%29pQ1}f;Q1;f:!#AN&>ug01nYS@!%6q&@U!#Fi&wQ4Y!#\0,@V!#Hz'f5O2S@Wf<!#Ho+!#@H+;O2S@XQ1;f;!#G=$@YO2Q!s}'f:!sl,6O2f=!#IZ,@!'Ce+f<O2f@!s^:7O2S@[f>!tL3f:f!-,C$f<Q1[f:f;!#DK$!#EK+8!#E>$@\Q1[f9!s3&]O!'r9&@]!$Z/,1[Q!sN$Q1wf:f8!#EJ4!tI%!s+P!$ZdB!/Z@-m!s+$n!s+$o!$OE$!s+$Pf0Q1;fq!v{&^!vO&cO2S@_fcfjfq!$[A'!/Z@,fdfkfrfLfCfifBfpfAfwp,2HxO!#\R$!'tQ~!'tQ+>i2p2H!sJ%pi2q3H!/r4%qi2r3H!/-V%ri2s3H!t'&si2t3H3!/`a$ti2u3H3!/`|$u!#hyBi2v3H3!/a_$vi2w3H3!}A%w!s`Ex3H3!#q}$xi2y3H3!-=R$y!s`Ez2r!#~}$zi2{2q!s2%{i2|3H3!sK%|i2}3H2!&Yk$}i2~3H!w4&~!ui&303H!wY%30i312r2!s2$1i322q!s2%2i333H!#3h$33i343H!,\V$34i353H!-g7$3!w2%ri363H!//U$36i372r1!s2$7i382q!s2%8i393H!/Y6$39i3:3H!/{+$3:i3;3H!/vm$3!#cD$qi3<2H!u9$3<i3=2r!tK%=i3>2q!s2%>i3?2H!uP$3?i3@2H!tb%@i3A2H!xM$3!z&%!/|u$9i3B1r!s=$!z5%!'t:$:!s+$<!s+$=!s+$!$;>$?O:!#m#6!,>B,O2S@`eQ!s&'!#lo+]Q>b!$~P/!#wv;!sr-!xo$XS@a!#mQ0N!#3N%bQ10Q4JO1S@c!s|$!#mA,3RshQ>oQ>rQ?YQ?[Q?\Q?]Q?^Q?_Q?`Q?aQ?bQ!#U|0Q?NQ?PQ?QQ?RQ?SQ?TQ?UQ?VQ?WQ!#YW1?7Q?9Q?:Q?<Q?=Q?>Q??Q?@Q?AQ!#`'2tQ>xQ>zQ>{Q>}Q?0Q?2Q?3Q?5Q!#ci1?CQ?EQ?FQ?GQ?HQ?IQ?JQ?KQ?LQ!#]~0!#Wt7!#WU$!#WJ'@c!#TV%@d!#W7?!#Vp$!#Ve'!s],!&]X?}Q!#V3$!#V$'!s^,f!#n|'?tQ?vQ?wQ?xQ?yQ?zQ?{Q?|Q?}Q!#S`~!#S`$Q2!#SNK!#QW'4?!#QW'8<Q!#QR&!#RN7!#T&3Q2p!su4;O3Q@7!#R@W!+C`'4A!#Q|-!s=&6Q!/|o$f!&>r86Q2wO4!+hk0!%uYC!+B2Z@!$95A@L!#L#~!#L#4!$:G%|Q3dO3S@g!#Hx+@J!#Hjg@!/+?A@=!ug~!ug62|!uY-OQ@=!uY7!uB;!#I$A!#Hr1!%hj$!~J$!#Hd+S@h!#H^hQ!}i5!&,%$9pQ1;f6!#Gh&!#GW+[f5!,>1$@i!#F'+4O2S@jf8!#GQ67O2S@kQ!/y1$!#`s%l!#Fq+7Q1[Q@Wf9!sb5[f5!#9l%mQ1[f6!s3&n!#FI+n!#FI1m!#5k'!#E|df0!#E</1S!#E1%!#E,%O!#>`$!#E$~!#E$,!s+$!#>~$!#~D$r!s+$!-mk$t!#DWH!#DP$!#DIH!#DB$!#D;H!s+$z!s+$!%Xi$!$qL$}!s+$!#Cr%pB21!#DF$3!#B>$!#CX%!s+$!#Bj$!#CJ%!s2$!#Al$!#A~$!#B8$!#Bb$:!s+$!#Bz%!s2$<!s+$=!s+$!vD$3?!s+$!wX$!#BV0!s8$!#BQJ!%1J&!#Ai4!,#W-O2S@oeQ!s&'!#BY+^Q>a!%0X-!#B,,p!/%q-!#Av/2Rp!#Au%!$:{~!$:{L8]Q!%2W$1x!}m%!$0,=@!$0,>@p!$OW\!$:y4!,x3D!,v_,!#7'9!,wiC!#Ye';!/Ey$!,wf,!#6pN!u<,!,w:$8e!#50%!#So,Q!,w5@Q!,vw'@!$1w~!$1w~!$1w~!$1w/O:!%,~2!}v5!+Th-O2S@reQ!s&'!}v,_Q>`!%,4/!#MQ<k!#ML-s!~E/!,L-%Q2kQ:]p,2Rs!$;N%:]O2S@t!$;N~!$;NU7GO2S@u!~B>u!~B?u!$;I~!$;I<:!+Rl+!$;I9@u!$;I'@v!y>%!yP-!|P~!|P~!|P|!#9q~!#9qM9@Q!%70$!,`1%@!+z[=@!+z[>@w!$Mf~!$Mf-!,_\B!%5$$!,_NR9F!#Fj%9E!}W$Q!,_8=@!+|Kh!$M;~!$M;~!$M;H!%4k&!#8g5!+@/$O2S@yeQ!s&':v!#8b$O2!+>V1o6S@z!-s{&!$Zr,>eO3S@{O3S@|eS@}Q@|Q2>Q2I!$Y2$@~Q@{O2SA0Q2^Q@~g020<SA1Q4ig021CSA2Q6sQ2\Q2cQ2[Q5o!s/7GQ2[!#Wx$SA!s'$4Q2cQ55Q;MO1g022_SA5Q6~O1SA6!sA-QA5!,xi'1SA7!sA07!sO3DO1!s93!{B$G!s9'!$`;&SA8!s,%9g023dSA:Q5GQ;PQ=8g0250SA;Q2KQ6WO2Q>TO5SA<O7SA=Q!vF$A>dQA>g025PSA?p,2fxQ4iQ!v#%A4QA9!sq%Q>T!-y~$WQ6XQ6YQ6ZQ5GQ!/9&$Q5Ig026[SA@Q7!-|n%AAQ2cQ;MQ6^!#H4$!s4,!,&&&!s9-i!s40j!s40k!s40l!s40m!s40n!s4/47!s408!s4+7K!s/%g027dg028lSABQ7DQ7OO3SAC!sM'!-p$%!s4&=!sr,6c!t$/6d!s40e!s40f!sg,P!s/'F!sF-!un+g029XQ4MQ7NQ;IQ78Q!$43&1O2!#_v$!sY&!v,-v!s=-!v$,;G!s=-o!tO,NQACQ;H!ss0q!t|0r!s40s!s40tO!z;$!z8$3!s$aSADQ2cg02:`SAEg02;f!-u3&7Q7NQ6~!wC$0!uv,4Q2GQAEO1O3SAFQ2gQ7JO1SA!u`$!&:=11!/TaR!s%m2:O!/@<0AH!s71!s$5SAI!sIE!ub$!/Nm$AL!ui4w!uiK!si$!t1:!}i$NO4SAO!t/4xQ!s@%P!s@4yQ10Q!u[$4SAQ!sE&!&=I80QAIO1SARO4SASQ!&=Q50QAJO1O!&=<&!&=E'=5!sT32h!ui3AM!uC/TO!&>%3!#UB&!sB8i!s=9j!s=9k!s=9l!s=9m!s=9n!s=847!s=98!s=86_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9!wd96!wd96!wd96!wd96!wd96!wd96o!s=9p!s=9q!s=9r!s=9s!s=9t!s=%!&Em&!s$cSAU!s51VQ2cQ=?Q76!s/'5!s/'>!s/'A!s/'H!sS-GQ=?!#76$W!sv/XQ2!$z%&=?O2SAYQ!&DN$!sf%76!uZ%!s=0A!s=9>!s=95!s=&GQAY!#:&+SAZQAW!tK&>XQ;MO2SA[Q;O!s4%Q>_!/&s$A\!sx$!s@/^Q7DO4SA]!s@4]!/-C,A^!sE4\!sE,!sB4[Q6~!tu&[!vF%_!tz,`O9SAaQ:}!#FB%2>Q;Lg02<lSAbQ2I!+\C$2SAcQ;OQ!s9,Q!s[$O4SAd!/?<$Acg02>5SAe!#C<+2\!#C?%A<Q!+]6&8QAdO3dQ2]Q2>Q5@Q5HO2SAff6f5f4f3f2Q5}Q@~Q@{!s+$!#H'+f0O3i3C1lpB013CSAgf1QA=f0O6ON!/=`-g02?6SAhQ6[g02@;SAiQAaO1SAjf0!+VH$!/P&&Q5jf0g02A?SAkg02BGQ;Pg02COO2SAlQAjO2O2Q5oO3SAmQ!/NU&pB113B!t9%DRSAn!%%7,AaO4SAo!/If?8S!tj%EVSAp!tj$O2O1SAqg02FXSAr!+WM$Mg02G_SAs!sI%3SAt!/?m%!#~2%Aui3D1R!v/$DSAv!/Lh%AQAvQ6If0!s1$uQ1}Q!v+$QAjf1!uw+AmQ!+]N&!-km$Q5qO3SAw!uZ2Q!uC=1QAqQ!tc0!tE%!t<+3!t<86!t<-x!t<M4!t<5!t&57!t&-y!t&M5!t&2!v]&!t&19!t&-z!t&M8!t&3!sT@9!sT0!vn&!sT<<!sT1!sL:=Q6;Q!/]/+8PO1Q5SO3SA{!s`&SA|!%@h&SA!/Qc;!+_~,AAO2O1Q!zi+QAFO3SA~!tXB>Q6;Q!tD,B!#w1%ef0O1QA|!-?0%8PQ2K!si;?!uC0!/Os$SO3SB1!s|&!u=$Xf0Q5!${Q$SB2!t]@!/IS'SB3Q67Q69Q5}!#4I$!s+$!/Nv90!#Q#%O5SB4!sx+A!sx0!tY$^f1Q66f0O6SB5!/K,:@!tX26Q6>Q6?!tX&6;!tX3!sa-Cf0!t@3SB7f1Q6=!tC%8!s`;B!/LJ/SB9g02HbSB:Q5AQ6HfCQ3Z!tD<!sb2;Q1!+j#+fCQ!/bY$]O3SB<!sA3aO2Q5bO3SB=!sA3dO2Q5fO3SB>!sA3!/`v0SB?Q5iQ!/_2-E!}V+!#pU,\SB@O2SBAO2SBBO2SBCO2SBDf0Q3ZQB<QBCg02I<SBE!t9,VQ5>Q5X!/RT&>Q5XO2dO3SBFQ5ieSBGO2SBH!#7r-IZSBIQADQ!sB%J!|,$!-t&%2J^QABp!,W_+itsO3SBK!1B{+BLO1SBMf?QBGO1SBN!#;e%BMO2SBOO6SBP!u`&BHQBMO3SBQ!y4&BMQ5@!sC%f0!w:$!xt'Rg02KdSBS!|^$@Q58Q58QBLQ5\!%KM&@!$&M%58O2SBT!%6y&!%LL$!$'t&0!tw+Q5\!t,&XSBU!#gO~!#gOJ!ts'Q5[!tt1SBV!#gV<!sB%!#gV9!sC$!#zIw!#yeE{!sj$!/zf%BWQ3=O3!$W\,=QBW!-`kI!s+$!#yz3!vN+3t!-rZ$SBX!%I4$[f2QBX!-Ri+!#yw-!xq+Q1f!{/&O!&t-&B!#h;$!%,&~!%,&~!%,&~!%,&&BZQBKg02LASB[!~g1!|R~!|R;!&?#[!+Ig+!-DDKB\!&>U&5!-DD8B]f0Q2!1P9&!}D%O!%O|-!wp&SB^!s/$!ws~!ws'!-/Z~!-/Z?!}\,!&8>,!'wpD!$mo:UQ2}O7SB`!$@XB!'wpO!t<>!$@}?{Q2UQ8qO!$?f'Ba!$?bW!'x4:}Q3WQ<NO2Q<OQ<QQ1}!+2S%3!-o3+!z;%!s+/!$=Y6!'wk@p,!,|&%!'wn0!s+$!#}=~!#}=~!#}=2!&#8F!-&v8!$N,0@!$F\$6!wg$0Q4dO1O2SBb!s?&4=Q4?O3!$N|'!s<+2p!s:6qO3!sw0ATO2SBc!s:&8;!s\$!s$'Q!1M:8!$N6/8@!+=t-f1Q<AO!$xnD!s=:!$ozEV!#=M'!|{@g02MO!s?7O5!$JxI!%xt$!&BP-SBd!$L=Y2X!s_C9h!~z,A!t;%!-9-C!#A@@@Q33!+>J+SBf!$OYY<DQ:=O!+@lZ9hQ8B!sd\!whC2UQ!1RC+Bg!-8m1!sc?BWQ2U!&zE,Bh!$phc!-60E1DQ=!1oU&BiQ1=Q4VQ:D!#6M-SBj!+0&$!+B:%f7Q<j!#X?$@k!-5g'E!-5g$;Q3t!0T>$!&H`B!#7UB!'lQ/!s+$Q!#7a$22Q24!$N;,!#F:+f5f9p+01C!#?V$!#7y'SO!$I:$!#7t~!#7t9!s+$!&{$&BkO5O6O8Q5UfD!,?K$Blf0O6i3E1QpB213EQ3ZQB=QBBQ!#Qq4`!#Qq,`!#Qq%m!#Qq$nO2SBo!#Zh+!#Ql%!s=$p!#Ql$bf?QBnO1SBq!#e|&bO2SBrO6!#Q:&o!#To%s!#Xz&b!#Q:/b!#Q:&QBr!u:&aO2!#W5$t!u5->QBA!u56c!u5-c!u5&u!u5%vO2SBw!u54!s=$x!#S{%g02N3Q4M!0:V%ave!$$S'2SByO2SBzO1SB{f?QBvO1SB|!#Su&{O2SB}!u^,wQB{O3SB~!#Sr&{!u^0f!#Sr'C0Q!#Sm2zQ5eQ!#SY'B!%xp$^Q2Kf0Q5e!#SM'C1!#SM~!#SMPBy!th$SC!%x%=C!%w_>C2!$;qs!$alF!-~z&!xU+O3SC3Q7a!%$#%!-F4%!#S=G!wm+Q1[f0!sy,Q1wf0!$zy,!#S+%!#Rx$av!,fW+C!'c-~!'c-~!'c-~!'c-0Bzg02O;SC5QBy!{e~!{e:!z0C!#M}PaQ<U!%0na!z|+AIO1SC6O2Q33QC!zo,!sc?C3!'PN+AR!'PN+!&F3M<!0cN'QC6Q1[f1!#60,C!1Xh%C7!t,%!$Vd/!{e+p!+5o$!t/%!#Th0C!yg%!$Bx~!$Bx$2!#;z,dO2SC9!-{7&!#9f%?QB@!#9f5g!#9f,g!#9f$C:Q5ieSC;O2SC<!#9f2!s=%=!#9f%!#hb$f?QC;O1SC>!#;{&!#h{&2SC?!#9I'!ss$!#i<'C@!#</&!s:&!#9U/!sN+!#<;%C?!uS&h!#<;%C!}g$3Ef;!%Es$SCB!s/%i3F3Hm!$da$!vl%?!s25i3G4__rc!s4$GpB0!s:$H4Hinv!s4$H!#3A&1110!$HL2012?i3I3Hfr!sS$I!sSEJ2H!#zL$J!sRC!s+$]!#4h'!sL-12e000i3K2e0!u/$Ki3L5Hacc!ud%Li3M4Hac!uL%Mi3N4Hsok!s4$Ni3O3Hfb!s3$Oi3P3Hv!s3%Pi3Q5Hpin!sk%Qi3R4Hsc!t0%Ri3S3Hs!sx%S!ti$!0Ga$c!s+$dfAf0f=f9f8O9!uU$Kf0O1Q6DQ6JO1SCCg02PG!&g:$A!#>'~!#>'J!+;B~!+;B]<A!+;=+!1\LF!${B,!+9>bQ<ZQ!+7Q&SC!#4@$!#=W~!#=W~!#=W~!#=W%f9f0O5SC!-^5$;Q?8fAO2Q1;g02Q`!%iD%0Q15!#5T$Ff!$Yx$CG!sV,BO2SCHQ1;QCF!s3%I!$$|$!sE%DO2SCJ!sE&EO2SCK!,ky&!&2N+S!$O1$!0Da?!0DVQfFQ!0C}2Q6XO3!$P9$O4SCLO3SCMQ!0@X&Q!0?e;Q6^Q6|O1SCNO4SCO!sV':Q2\Q7;QCN!$7<,CP!sE/g02R>g02S0Q19!/mV$CQQ!sn%RQ7YO3SCSO3SCTO3SCUO3SC!-sG,7]Q!0:jM!0:R~!0:R-g02T8!%oO,CW!0tn%?;!#VC/CX!#4k@!0:jefC!+=,$CYQ1sfG!s3&ZQ1hQ<]Q1WfO!s9&[Q3OfR!s3&\Q3pfU!s3&]Q4kfX!s3&^Q1BQ!09T%i!|6-T!|Z-!|r%!}2%C!#3<~!#3<~!#3<`!s+$iQ7jQ!08x+Q7lQ7nQ7rQ!01j~!01j/CWQCXQ85Q87Q88Q!00Y~!00Y04sQ1sQ4tQ1hQ4uQ1WQC\Q3OQC]Q3pQC^Q4kf[!yi&_!+-\3!s%$!0/F:!%8V/5Q2wO4SC`f5!#<=&4BO4SCa!#<@M!0'gbQ8NQ!0$a'3!1Rn&!%Gl%!y3%!|95!#<O~!#<O~!#<Os!s+$!#aD%p!vP$!-%f'!-DG'!0$CBQ8S!#;ixG!#;iBbQ6vO2!%x:$1!0%R=Cb!#:z%c!-'8:CL!0%R%Cd!#>=%CMQ77QCU!#;5+8[Q!0$l~!0$lV!#3i$!#3]?!0$LfCYQ1sQ!#:W,QC[Q3OQC\Q3pQC]Q4kQ!#:;$!/{v%!#:;~!#:;~!#:;~!#:;0!y6~!y6R!/{ue!y6N!+=d$!y6~!y6~!y6~!y63SCe!y9~!y9S!/yye!y9N!/w\$!y9~!y9~!y9~!y95f!/wb9CL!/wb$Cg!/mc'!s<%6vO2SChQ1<O2SCi!%Jz'Ch!&xi$Cj!s4$gQ4f!$ZY$!#;i27O4eSCk!#;i+COQCTf=!#>cHCb!tf$!t+%!/^j2!#=K6CN!-gz<CLQCO!t]$l!t]-PQCSf5!&FC+!un%CNO2SCm!v:'!/x}'CnO3O1!s|3P!s|$o!s|-RQ7Y!'gb$!sv&QO2QCm!t_5R!sa$p!#?%,!/xk0!/x,-!/w_~!/w_/!~@F!/wLf!~@M!/t\%!~@c!%1r~!%1r~!%1rE!s+$i!/tb/!/t?~!/t?V!ylG!/sre!ylN!/pr$!yl~!yl~!yl~!yl3SCqQCeQCf!/px5!/pp;CL!/pp$Cr!%O2,!#98&!#9,%r!&G[%!#9,4?O4eSCs!#5m,!/pj09PQ!/or~!/orE!{4F!/oxf!{4N!#Wa:!#M_~!#M_~!#M_~!#M_~!#M_K!/n8f!y6N!u|%!y6~!y6~!y6~!y64!y&/!yB/!y6~!y6:!/lye!y6D1B!#f^$Q!/j]%!y6~!y6~!y6~!y64Cq!/jcL!#L5+=!#bU+!#L5D!#K7'!#b\>@O4eSCt!#;j,!/k40!/j\0!/j@'!/io~!/io/!{H5!$N=&!&?N<!0vr66_O2SCuQ!/ix;CuQ!/ij_7Q2v!&$K%!/i>F!/gbD!&P1V@L!&P12Cv!$TOY@MQ3:!$U5D!/h=D!/gh[9hQ!2yy]3>Q3!$WE\3AQ@!tJ/!/eY0O!&H1g!s+$!$VY/i3U4__p4pB013U!{PE9oQ!%}x'<O3Q!&Gc&Q1!%~X&8O2SCw!$V[&1>f7!2'w+4!1[^$4[Q1}QCwf=!sK&;!s_+xf?!s:%CxfA!/es-8!%~S/f9!/es$Cy!#Zy+y!/es$8O!&Ew~!&Ew$!$X%/pB113Uf!/f3+Q1;f\!#\V%zf\!/fB@EfKfXp!/fF<!#8`$!$XM~!$XMD!/fLE!#_\$~O2SC{!#MO<{!#MO;BO4eSC|!#8c,!/fQ2!/eq]!/eW~!/eW/!#ASF!/eGe!#GcMx!x5-!#AS~!#AS~!#AS~!#AS&!/d\59~Q:3Q!/_d~Q:6Q:8Q:9Q!/^M1!y^F!/^Sf!y^%4sQ:7!$/k@Q!$/d5!%x32!#@4/!s6':;!-0}0SC}!$/XC!/]fe!&l%,!/[+ZQ:EQ!/Y;-!$00M!|X~!|X~!|Xj!s+$!$002!/YAP1[QCc!#K;MD!#K6@EO4eSC~!#9Q,<Q7TQ!0i5'CnQCn!0i50CL!0i5%D0!s]-!/Yk0!/Y2-!/Xn'!/XR~!/XR/!#Kk6!}SD!#Jg1:;!&L#$!}U'!}PDN!}-C!#Iq^:@!#F{,:Q!}lY!u|0:R!#F&%3!#F&0SD1Q1}Q8Ff5O2SD!#E;+Q1[f3!&FF$D3!%}/$1[f4!#EA$D4!#EA'D4!&}'$D3!%-DPf0Q!#D?$!/X3&EfKfXO!}>%!#Ci~!#CiF!%|1&!#j3:FO2SD5!v4%!#C]0D5!#C];I!|S$6!|S-!/X/0!/W4N!/Vu~!/Vu/!#<lF!/Vke!#CLL!/VW%!#CL~!#CL~!#CL~!#CL0!/V32:cQ:gQ!/QZ~Q:iQ:kQ:lQ!/PC1!y[G!/PIe!#CI+j!#CIFQ!/LG$!#@[~!#@[~!#@[~!#@[K!/LMI!#dq+F!#dq,k!#@W>K!#@W@LO4eSD7!#6K,!/LW+:Q1>!#7P&KO2SD8!s4'PO2SD9!st5QO4eQ!/L]$CMO2SD:!/L]:O6!/J?,C!/K{'0QCVO3O4SD;eQD;Q!/LU%!t3,bO3SD!/Kk'!/LdiCR!s/'!$`-&COQ!/LO6O3SD=O3SD>!/LQ1CbQD>O4SD?eQD?Q!/Fu5!$NdyH!$NdAD@Q6v!/F\3!/HB&D@Q!/H::!sD%7F!sD49!sD-=!sD4;!t$-!/HB<D@!/HB>D@Q!/H:<DAeQDAeQ;KQD@!vo$;PO3SDBeSDCQDBQ3ZQ!/E'$!/Dm$!/DL$!/D2$!/Cp$!/CG'!#b:$IO2SDDQ1;fI!#_F$DEO2SDFQ;lO2SDGO2SDHO2SD!sO$JO2SD!{s$LQ!/Bq~!/Bq5!#8LE!/Bwf!#?%L!/@M%!$DZ~!$DZ~!$DZ~!$DZ0DM!&u[/!yE~!yER!/?Be!yEMC_Q;wQ!/<Y$!#>k;!yQ~!yQ~!yQ|!s+$!#>k'SDNQ!/<_$DKQ!/<_~!/<_5!$7JF!/<ee!yeM!/<e%!#4+~!#4+~!#4+~!#4+1O!$1=~!$1=P!/<qf!$1=L!/:\%!y9~!y9~!y9~!y93O4SDPQ!/:b$DJQ!/:b~!/:b5!yMG!,64e!#3`L!,640!,>k0!ybc!$S=~!$S=~!$S=L!yK~!yKR!/8/e!yKN;Q!/4v,!yK~!yK~!yK~!yKAO4SDQQ!/4|$DIQ!/4|~!/4|5!#@iF!/5&e!ybN!/4]$!#er~!#er~!#er~!#er0!xj0!yBF!#3r|!/4ie!y69pQC\!y0$!#@f&!/4i4!%GO4!$%h1!%tw'4!'D`'!'D&L!$%-,!/07\Q!/-xC!vs$!/-x0!#C>~!#C>~!#C>~!#C>3!,s8$aQDHQ!/-~~!/-~5!#65F!//+e!#65M!/-_$!#Ox~!#Ox~!#Ox~!#Ox1!$fW~!$fWQ!/-kf!y9N!vE%!#3`~!#3`~!#3`~!#3`1Q!/%C$DGQ!/%C~!/%C5!yJG!/%Ie!yJN!vD%!#Bl~!#Bl~!#Bl~!#Bl0!y6~!y6R!/%5e!y6N!v&%!#3Z~!#3Z~!#3Z~!#3Z5DF!/5w%DDQDE!yJ~!yJR?!#OH>>Q1<fd!+yC@!sJ$i!+y$,!yXMB\QB]f0Q1;ft!$[w$tfp!#V@o!#4'~!#4'~!#4'~!#4'y1;f_!x3%!yf=;fd!sI+!yf;;fi!sJ'!yfR!&T%[!$g+:!/6OG!,5A'SDT!$G\,DTO!,RpN1}f1Q4~O2Q5v!$F73!-Yk$Q1<ft!|2~!|2~!|2~!|2F!/5{~!/5{A!|FF!%yef!$#sM!vz%!#P:~!#P:~!#P:~!#P:1!&kFU!y3/!yE%!#C^i!/0Fe!y9-fLQ2BO1!#6H@!$s|5!#_V,!%jKO!/-FhQ<cQ!/+A/!{&;!xZ%!#5N~!#5N~!#5Ns!/+G~!/+G;!{;F!/+Mf!#>YS!$_x7!$i~D!$i\O!/'~XQ<gQ!/&h/!#Fy~!#Fy~!#Fy~!#Fy~!#Fy]!/&tf!{1~!{10!$r1D!{1/!/&MWQ<kQ!/%7/!#Ex~!#Ex~!#Ex~!#Ex6!/%=~!/%=:!{EF!/%Cf!#\EM!/##$!#bU~!#bU~!#bU~!#bU~!#bU^!/#3e!y6N!-|?$!#3Z~!#3Z~!#3Z~!#3Z2!,O7-SDVO!-|G7Q<p!$_IxI!$_IBW!-}_$DXO2Q1;QDX!-}_9DW!-}_$DY!sO&Y!-}69DW!-}_$D!,%~%DZ!sO>yO2SD[!sO&[!-}_9DW!-}_$D\!sO&\!-}_9DW!-}_$D!4ju%D]!-}_9DWQ6|O2SD^!sO&^!1av%!sO7}O2SD_!sO&_!-~09DW!-~0$D!4<+%D`!-~09DW!-~0$Da!sO&a!-~0>O2SDbeQDbeQ<{QDWQ!'\c$!-}i'!-}X'!-}G'!-}6'!'fZ'!-|l5|Q4}O4SDcQ!-|&0O3SDdO2SDeeQDeQ=:Q=;!zVyJ!zVA!-}6$DfeSDgQDfQ3Z!-zg-!t_wK!|7ChQ=@O4SDiQ!-|D/DhQ=BO4SDj!s>5DO4SDk!s>5FO4SDl!s>5HO4SDm!s>5JO4SDn!-};$DoO2SDpO2SDqO2SDr!-};-!-|q-D!%0H~!'/d:!#:GE!-{]f!#:G$4sQ=T!$x3G!-y:$!$x3~!$x3~!$x3~!$x3BSDs!-y@6!$wr$Dh!&+F$Dt!&+F$DuO!%20't!-}w+O2SDveQ=^QDh!-yY-Q=`!,d[,DhQ!-y-&!s1%!,dM3DieQ3ZQDjQDr!~p$dQ=!#gj~!#gjQ!-xvf!#B`L=fQ!-vG,!$U>~!$U>~!$U>~!$U>~!$U><!#5p^!-vSe!#5pShQ=if0Q!-sb$}!y]/!#6,i!yc~!yc~!ycN!s+$!$oM'!#5z573O2SDw!&:y%!#5w&w!-xJ+!-I@%Dh!-t'0k!#5t1l!#5t+!-sg5Dj!#5t$kQDq!&%V+!-sH~!-sH8!#QbF!$d@~!$d@A|!#6$~!#6$~!#6$~!#6$~!#6$w!-sZe!#6$SoQ!-qA+p+01@!#6'~!#6'~!#6'~!#6'Q!-qJ3!#63+=O2SD!2fK$!#63+!4T},!#682!-qj-q!#681r!#68+!-qN5Dk!#68$lQDp!%j?-!-q/-DU!{p~!{p_!-q5e!{pR!$#~p!-oLhQ=vQ!-mN-!%H^~!%H^~!%H^~!%H^D!-mT;!#OU+~O2SDy!}L2y!}L=!-mt-x!}L2y!}L,!-mX5Dl!}L%mQDo!%X-+!-m9-DO!}J~!}J_!-m?e!#:<S!%9P@!{]~!{]~!{]~!{]0!-k03!#9|+FO2SDz!{V2z!%`C$!{Q2!-kK-}!{Q2~!{Q,!-k/5Dm!{Q%n!-k//!-j'$>4Q!-iP~!-iP;!{NF!-iVf!{NS!-g1$!#BL~!#BL~!#BL~!#BLBQ!-g7~!-g75!yWG!-g=e!#OnL!-e}%!$$b~!$$b~!$$b~!$$b0!-e~2DMQDsQ7lQ>;Q><Q!-d|~!-d|/!yXG!-e&e!yXN!&gdh!yX~!yX~!yXNSD{!-cp$!-c@'Q!-_[~!-_[2!yNF!#>$$!-^<'HO2SD|!#}#%|!-_aRMO2SD}!sd&}!-_aSRO2SD~!se&~!-_a2!z\NNQ!-[G,]!-[G&[!#^/~!#^/~!#^/~!#^/<!s+$j!%mJ%!-[?;DvQ!/,n98QDuO1!-[D<!#uY$!-[D'!-[6/DhQ!-[$&!s1%!#DX4n!-[$2Q!-Z{+DhQ>TO4SE0eSE1QE0!,6$&!-Yh?Q!-Yc>!$&HvQ!$&H@!-Z}2!y9$!-ZxLE2!+~\$!#Gn,fQ!-WZ?>hQD{!#:q~!#:qQ!-W:e!#3;M!%\7h!~u~!~u~!~uN!-Tf?!|>~2KfL!$3`AE3!'Dz3O2SE4eQ!s&&SE5!~h&!|'&dQ!s80!-V@0>mQ!-Uu:!-Uj~!-Uj/!|5G!-U[e!|5N!,IJ$!#D$~!#D$~!#D$~!#D$0E6!,lEN!,mAK!,loK!,ngN!,ocJ!z;5!-Ea>!-Da?!-Ca+!,lr~!,lrD!&j]B!s%/!-?uB!,lD'2o!+E%'!,mX'2pQ!-@n+O!4cX>6aO2!s71`!s7+Cu!,mX39O3Q!-@rX4Af;!-@V6!s+%uQ2Kf;O2!,m:-f;Q!-@e8!s+$@:!5z%-f;!-@w8;Q!-@mJ@M!&I&ZN!%$yA!-AK$_O2SE7!,kP~!,kP4!->[-@GQE7!,n'eI!-:I:>!6QI/!u0;!-<I~!-<I$4Q26O1O2SE8!%,4&E9!u';?!u'G!wLb!-<K-@OQE8!wLN!xMAHQ2UQ!-H8'!wBD!&u,V=!&u,1!yM[!,tRG!%2-'!uC-!-;g2!&rbo!4zH$!5Go$oi3V5__x11pB013V!s;$!3YhK!s%2@kQ1}f<Q!-:X/Q!-;G$@W!-:R-Q1}Q@Xf?O2Q!-:\->O2fB!-:\3@[f@!sa/;f?f=O2Q6C!&t0/!-W8&!$Xl,>f=!&sY$;f?Q1[f=f>!$WP$!tA'[f;!,sI$E:Q1[f<!s3&;!#q6'E;!&t%/Q!sN$Q1wf=!+Lf$!-:yc!s+5!&t:N!-;333V!%7g$!s+$!+MU+@^Q1;fjQ1@O2Q@_fcfqfj!&tB&+01U!'z+%!-;:=+01@p+01Dp+01Qp,2HxO!%[N$!&Wc~!&Wc+!,uG~!,uG~!,uG~!,uG~:!#Q3>E3!'WJ8O2SE<eQ!s&'!#O^+!-9/0!-8Y-@bQ!-8F<E6!-8F~!-8F~!-8FN!-8'>!-7h?!-7M~!-7MNp!'52Jo!#I&2!-7$'@4!-6c4!3xB9!#Hg+=!#I{+!-7g,!-7SY!s+%xf7!#H/,3!%q~3!#He72v!s\07!-7`$7!%r\Y!#?KPE9!#?K@E8!#HM~!#HM5!-7R0!#D#O!#G,\@!/Mp&Q!-cq\!-7R[!-bON!#EfV:>!#Efh:?!';j0!-8A-!#E6mO!~m<8FQ!-7O,Q!-8>$@j!-7P2CwQ1;f8!-8x2!-8#':!sU-!s@%8!'9G44\f=O2SE=!#Cr+7!#Ce%>Q@\!#Ch'@\!#Ch1>!-8@L!#C=Z!1bn$p+01U!%Vy$!-8e,!#Bl$!-8j2!#BX+!3wC~!3wC3!-8t~!-8t~!-8t~!-8t~!-8t>!#B[/!'Mp6O2SE?eQ!s&'!#B[+!-91^E6!#kN~!#kNP!-8|f!#kNL@!#kN~!#kN~!#kN~!#kN5!-5xF!zz/6~!zz:@eQ!s&'!zz,!-650!-5dC!-5Y~!-5Y/!zmG!-5Oe!zmN!-47$!$>q~!$>q~!$>q~!$>q0!y6~!y6R!-40e!y6N!'IDh!$&\~!$&\~!$&\N!-2/<!#<r/!&}q1O2SEAeQ!s&'!-2D$E2!-2D0!,i:+E3!--i$EBeSECQEBQ!-1v&QA1!,jU/2cQ!62c%!s/'A3O3O3SEDQ!-0Z-!-1L2CNO1Q!-0U%EEQ!-0P'DdQ!-0K$!$+djM!$+d3!-1K&EFO7!u]&GdQEGQ!-1C3EDQEE!td&!-1C%!tekN!te4SEH!-2F8QA@QAAQADQAFQ!-'F'!-$d'!-#d'!-#S'!-#=4!,~|'DcQ!,t}0O3SEIQAXQ!,rk'A[Q!,rO'!,r>'!,r$7CNO4Q!,qZ,EJO9SEKQD>!y]&2>Q!,qE3!sF$O4SEL!,qE&Q!,q@1!w<%!y$5EH!x$+M!,q\,EL!,q\%!,qQE!$3]vO!$3]BN!3mx&3CSEOf1!|Q3!uf%EMO7!,s$4QAhQENQAiQEKO1SEP!,rv7QAkQAlQEPO2!,rb&EQ!,rb1SER!sv$!,r`'ENQEK!,iv<!,r]&ENQAp!tL&SO!,jh%EN!si$As!s?&TO3!,oS,!$C{$3D!,rC'!uA+!wGxP!wGCUQ!vV,!u|4U!u|IUQ!ut-U!sa%!ul9!,t~'!ui~R!uiCV!ui?V!uiIV!ui/V!ui9!u[~fS!u[CWQEP!,xu,EQQ!,xa5!um,W!um@!'5w&EW!um/W!um7!,y1+!umwU!umCXQEP!,zN,EQQ!,z:5!,~#+!trwV!trCY!w2@4!w2'Y!w2/Y!w28!u[,y!u[~!u[7W!u[CZ!u[@5!u['Z!u[/Z!u[5!,}X'EQQ!,}D5!u[~2KfZ!u[C[!u[@8!u['[!u[/[!u[6!uA~!uA&[!uAC\!uA@!'?9&E\!uA/\!uA3!~[&!uA~2Kf]!uAC]!uA@!,8S'!tjw^!tjC^!v^/^!v^4!-';E!u,w_!u,C_!-+X,E_!u,$AFO3SE`!u0'!-+23B2Q!-&g'B5Q!-%A'B8QB9Q!-$'0B;Q!,}a/!,=r%!,}1+!ukwe!ukCaQ!,~>%BMQBNQBOO6SEbQ!,}G-BRQ!,}+7!,|p-!,|N~!,|N/!#W`E!,|:f!#W`LB!$cu-!$R/~!$R/~!$R/~!$R/'cQBKQ!,yI~!,yI=!yM%!,w=~!,w=-!s+$iSEd!{{~!{{A!$@e7!2pc<4Q<A!2p^+Ee!$+>B!'ot^<DO7SE!+:HC!,xXD!t1:8BQ!87%F!121,!,x'&O!,ha}D1QD2Q1}Q3XQ1;f2f!#F[&f8Q1>f5!%vG,8Kf:!s0%!61z&!,xb=!s+/!#}{<!,h?53LQ1;f{!'Vk$Egf{!2qv2j!/Ua$!,y5-!#xc$!#}s~!#}s+!%Ra~!%Ra^!+>F>!,yG6!,y7+:!,y77:!,y75:!,y7-!,y+'2o!,y+XC`!2`'55Q4A!$7`F!,w2D!,v?D!#34^!,u+F!,vr[4U!,vra!+HcF!sd:Bg!+Gw0!,up0!$4_a!#4?0!+F?CBiQBj!$3s%6!$3s4@k!/cp$>f5!,v,';!#4H$!&&9%!$46$4[!$QF%Q3tf8f9!,v,P!#4xHL!#4~4p!+E<'!,vE%Q1;f!6TH$f}!#4|%!,vQ16f:flfyp+01F!#D7$!#5A'SO!#5&$!#5<~!#5<?!s+$!%xC&Eh!,v[%!,vQ$!s<$!,vL3!,uy'EaQ!,un'QBqQBrO6QBsQ!,tv:!,tK'EaQ!,t@%B{QB|QB}O6Q!,sO-!,s9F!,r{~!,r{/!#IzE!,rsf!#IzLC!&Pr~!&Pr~!&Pr~!&Pr6BzQ!,pU~!,pU2!y?%!,lA~!,lA-!s+$i!,lG%!,l=>!,kj'EaQ!,k_1QC>QC?O6QC@Q!,jO3Ei!s/%!s=$!ts%?!s29!,j@&p!,j8Gp!,j1Gp!,j'g!tl$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$!-+h$!w9$3Si3W3Hs!#pn$Wi3X3Hs!$fQ$X!$'/A?i3Y3Hk!tk$3Yf0O1i3Z1e!sV$12l01021113Z1112!8j#$lQ6;!+{W,5H!s3-4!74S<!7--3eQ5Lg02TiSEj!#wP&L!1@t$EkQ5!#fe%Q5zQE!7T@%g02UDp!767&f0O4O6i3[2Le!u4$[!-a6$|Q5}!/5+%5~!#\i%!70VF!70?3NO1SEl!70?'EmO!70?IN!70?$EnQEl!-YQ&NO!70?0En!70?'ElO!70?/Eo!'|X%!su-!70?&N!70?$ElO3SEp!uN&EnQ6AQ6BQ!7-b$6FQ!7-MJEn!7-M8EqO2SErf0Q!7-@76KQErpB112b!s+$c!s+$!7,[&6LQ6MQ6OQ!4S\+!,e53!4Q-+!++/'!4QR'!+'~'!++8'!6{Z4!++n'!6zh,2\Q7MQ!6zF&Es!$%8'3SEtO3SEuO3SEvO3SEwO3SExO3SEyO3SEzO3SE{O3SE|O3SE}O3SE~Q!6T01E}Q!65w1E|Q!64T1E{!4|Z0?QEzQ!5uF1EyQ!5[61ExQ!5E$1EwQ!4}\1Ev!4}\2EuQ!4r]1EtQ!4Wr-!ux,!#9D~!#9D,!%L6@;Q5!4i[%SF!%YD=F!%YD>F!1A[W!#I<$!&cA1!7[ib@g02UdSF1!-3}+8oO3SF2!$z93!sn?F2Q2U!1+H+O8SF3!#LFFSF4!uO&5{!6St%!#WP$F5!#K$$!3{Z$!s8$6f!/[T7SF7!4cF&!#Ww$b!%N>/!#=E$!#=W$!#=i$!#={$!#<:$!#>S$!/R2~!/R2~!/R2c;Q:uQ:sO!4aE2EsO4eQ!4a5<Q!4a08E~O3O4SF8eQF8Q!4a'1EsQ:|O3SF9!4_W4F9O4SF:eQF:Q!4T\';XQ;qQ!4=L-!4-y-!3t>-!3_=7!3Xl~!3Xl~!3Xlx!3XJE!$gSAF1Q!~s+SF;!~v+!3W;\SF<!u$35{f2QF5O2SF=Q!3VVHSF>!-]l9fep!-]i8!~r~!~r~!~r~!~r,O4Q!2aB/!2\o%Q!2YU%!2Y3$!13:$!/Tq$!$If@!/TT42\Q!/TT-F?O3SF@!/5i$O7SFA!$H8$FBdQFB!$H84!sQ%!/RUGQ!/RP%NO1SFC!$G=+AV!$FE+A`O9SFDQF9!$E`=!sF$O4SFE!$E`:!u7'!$ED,FE!$ED?Agf1QFA!$CO86[QAiQFDO1SFF!$CO>FF!$CO+FG!/734!$-=-[QFDO4SFH!$=fB6[QAp!tL$O2O1SFI!//9-s!s?%3SFJ!$=v/SFKpB013DSFL!$CU'FLQEr!$@r$FK!uR,FF!$<{,FG!$<{5!ts=1QFIQ!tJ0!t1%!t$+3!t$0x!t$M4!t$5!sn,y!snM5!sn2!uy&!sn%z!snM8!sn3!sT@9!sT0!tB%!sT=<!sT1!$0u;El!/4H,FM!/5f'FN!$1QC[QFC!$04$!/5WD!t51!8z=%!$0K$FM!/5WHElQ!/5D<FP!tJ@!/1i+FQ!/5DA!/5,/!sa/!tB$!/5,,FR!#Qe:@!tA2SQEoQEp!tA&ElQB7f1QEn!sm%T!sm;B!#RT/SFU!$3M%Eq!/4RA!s]1V!$3s2P!$22VBZ!$'z7B!6&H~!6&HM!%0Q1?!40;6!#A`M!#A3,!#rjP3U!+rB0!sdQ<D!$%#G!3W9,!$%#+!#C#X!s+$!$$w6F=Q1}Q5uf!#4F$f6!4,V$!$$j%<YQ!5ZL,!$$cC!#Cb=!s+$!$$W+22!#Ch2l!$$I2!$z4$!#r3~!#r39Q!-iV'!#qy/!-Qs&p!#fJ~!#fJ~!#fJ[!s|$!-PbFCCQCEQ!-Gn$CHQCI!#:\$CJQ!-GF'!-Er7!-ET'!+d6+RQE{O3SFWO3SFXO3SFYO3SFZQ!-0y1FYQ!,tH1FXQ!,r{1FWQ!,r71E{Q!,qf1EzQ!,c11EyQ!,NW1ExQ!,=+1EwQ!,&k1EvQ!,&F1EuQ!+y'1EtQ!+ip-!#^U~!#^U7!#w4E!#^Of!#w4LF4Q!#[A2e!'i=~!'i=~!'i=~!'i=>;QD9QD8!+p&3!#[G$!+owUFZ!#[I$[eQF[!#[I%!+oh'EsQD=O3SF\!+nO4F\O4SF]eQF]Q!+j9-DLQ!+\6-!+O`-!+Bc-!+3`7!+,P~!+,P~!+,PdF<Q!#Xe<h!#Xe9!%2C~!%2C~!%2C~!%2C04Q!'=f/!'7P&!'6<%!'4h$!&2#$!${SRF?!#X]$^QEEQ!$yg+F_dQF_!#XU5^!$yg3!$xd>!#XM-!$wl-EJO9SF`QF\!#JH%!#XM7`!}S&a!#XM;!u+%!$vk-Fa!#XM?!$u56!sl'!$u5@F`O1SFb!#Xd?b!#Xd,c!$u52FdQ!$u52F`!$u5J!tL%e!$u54!s?%f!$u5IEUQ!u9,!t_4U!t_IUQ!tW-!$sp$!tO:!#Y|'!tL&V!tL?V!tLIV!tL/V!tL9!t>'WQFb!#[9-c!$q6B!tP?!$q6,!tP-W!tP7!#[a'EXQFb!#[a-c!$oq?EY!tP@!$nT,!tP-Y!tP8!t>,!$nT=EZ!t>@!$m7,!t>-Z!t>5!#\Y+c!$m7?E[!t>@!$kr,!t>-[!t>6!s|1\!s|@!$jU,!s|-\!s|3!wz&!s|,]!s|@!$5y'^!s|/^!s|4!#]HDE_!#]H&!$fG+!#\z3FPQ!#[j'FRQ!#Z['FTQ!#Yx3!#YR3!$d^X!$^N9!$[{~!$[{I!$J@28>!#Y;'!$[af!#Y]DEf!#Z#\!/FE]4U!#Z#G!6W@,!$\$-!$\&gB!$Ni?D1Q5{f3QF!65O%4V!65Y&5xf8O2Q3GQ!9fd$!0nM&!$\$I!#3V%!$\-Hp!$N-,3LQ22Q!$\,8o!$\/4!%U`$!$\/~!$\/@!$Me8!$B6~!$B6~!$B6d!tJ$W!s+$!$B$C!sL$Yf0O1!$At?El!$AtU!$?c3eQ5LQ!$Ao-!#C{$gQF!zm&QF0QF!:<;%g02VK!$Ao'!$+L~!$+LJF0f!#Xy9!#Xs9f<Q2AO1Q1sf@!s0&hfD!s0&WfH!s0%3OfK!s0&pfN!s0%4kfQ!sN&!$8ZE!$6|%!:4x%]Q2_!$Bv%!#4_;!#Z&3T!$6ET!#OX<!s@W!s+$!$%s~!$%s5O6i3\2Gt!{k$\!$Jf$]1g!{p3C1113]!s[$l!v]$!#dV%!}n7!uI'!~<+d!sLH[!~bC!|v=!#AO$p,1R!/PG$VkO!8SX+!#J$02[Q2K!$L0$XFg02Y]!8fA42[4!#B-&1!0$M,0QBF!0%F%!s>3m!0%C%!s>3u!0%@%!s>2C:!0%=/!#Oz1!8a}$C:Q!8bd-5k!/@m,k!$Jl$!sF0m!sF-m!sF/Bm!s/'u!s/'FQ!8bx2Q5oO3!#Q//!8bL+!#4k,i3^2Rx!wU$^!s+%i3_4B1!wi&_i3`2P!s2%`i3a3P!1Az%ao").
Qed.
End Pull.
End FXG.
