(* ZIB_A, arm group LEN (g-residue,           ): the distance code's second level on the dsl ASan image, its loop head
   and its hit, in the footprint form:
   - ds_have2: from dist_H2 with have != 0 to the pull dist_P2;
   - ds_call2: have = 0: in(in_desc (frame 432), &next) with here.val parked in s5 (a4 is not saved by in()),
     ra = ds_R2;
   - ds_ret2_ok / ds_ret2_null: from ds_R2: a4 = s5 (here.val back), s5 = in()'s answer; on to dist_P2 when it is not
     0, else to the in() failure stub;
   - ds_end2: from the hit dist_B2 (a0 = the second-level entry, a2 = its bits, the link's bits in a register):
     here.val (a4) / here.op (a3) behind their shadow checks, hold >>= link bits then here.bits, bits likewise,
     a1 = op & 64, to ds_E.
   zlib 1.4 (G, subagent of           ,           ; read off                                  l.125813-       and
   l.125863-      ): dist_H2 = + 0x1d20, dist_P2 = + 0x1d44, ds_R2 = + 0x1d38, dist_B2 = + 0x1de8, ds_E = + 0x1e38.
   The failure stub of this site is the SECOND one (+ 0x2750, IbIn6a.pcb_innull2). ds_end2: the link's bits are in
   s8; `mv s4,s6` gives s4 back the value the link saved (S4); then s6 = strm (frame 264), s3 = left (frame 392),
   s10 = in() (frame 400): the same exit registers as IbA_DistSym2a.ds_term. No in_desc load and no S + 144 reload. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbIn6a IbA_LenFast2a IbA_DistSym2a.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_IbA_DistSym2b () := KReplay.lz_vm "#$C0C99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees3J6S7InflMem?code_bits_rangeI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s]+7Numbers7BinNums1Z01C:!trT8ZlibSpec6zmodel<InflateState9!u'+!tb>t!tb@2!sD=8positive!sKI3!wHb>!uC$val!wG%!vJs8!t,'!tub=!sn$op!tty7!t+&K!z=<1!xY<3div!sC=pow!sC<7div_po!y\=>pow_pos_nonneg!x}G1!|P84True!|Q>:pow!t3&C4!sJ&9micromega9SatDivModCZ_div!sP&!sW'!ur<sub!sC=add!sC=mul!wQ82eq!uX49Datatypes:comparison!ub>7!sL%!#3q,!}V60K!t3;4list01I!vE5:ZM!s1';!tB%!zX$00I!srA0K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!wg8!sp22K!urA1!sF<6option!xV8!tZ65!wJ<8B!up&C!zw@CZ!sT$Checker_sou!x#?bool!|9?!sF$!#4@82eq!yH8!tZ-=!tZ0C!{1<4fin!#3R<;le_lt_tran!#6g<Bdiv_le_upper_bound!~_B!wW7!~_;!x'E5Psatz06!sOK5!sOK7!sOK!{+?3Pol!sGE1!t9K!{t=3nat!sEC1!w?N!#3:F!~gF7!#CQ=N!xL8!t335!sJF!#3NE5!#:R=N00I45stdpp9bitvector;definitions2bv00C!sI@;bv_unsigned!sPA5bv_eqK!t?D1!#=]7!#?u$1!#DAU2E1:SymEx2Expr2zw!tuA4BvWfC!tQ76eq_!#:34!#4J&x00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapI!u?U4LibA5ExecF7mstepsF00C<!snUD17b3DUA3Tr23D6A6Segs6a8s6a_segsC8!#GQTPropExec4mkst!tcn7s6a_rom!tb`getr!#7o;4land!ynY9!yn%Tac6reg_in!#:vA!#4V,5Lists7ListDef6Forall02I!tVX6!tV%8sidecond00C!snac_denot!v4c3mkEC!#7A;app!w=dNoVals!smc2F0!uadF0'K!x'i5K!#5;b4expr0:!snj3!snj2!snj1!w-j1K!#7V?5Instr;branch_!sX$2!#5/f9ShadowSym6sh0_rd!#=[D3!#@OM3I!#J7B0!#6J^3rdn!#<sded!#L,C1!#<<:?!s<26BvBase=bytes_le_to_Z!#\%ctab_read_val!#E|C3Op2!#@&Z6MemRel<cell!t@%at!#?e78!#?e$_!#:h<6modulo!sF=of_nat!sF<9mod_small!#MP5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!v>9!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#Ke?0!zkb<!zk,op!#]Z<add_0_r!#?iB1!#>y_9scs!#>zh=!t^%_o!y|%!stb7pins_ok!#W?<prod00I!#:Ah!#X/=!t6$1!{$,7!y@&?Relation!|r,flexivity!sTEBPreOrder_R!s]&e!#X,?preorder!tv<!#dG-2!#8?dv!x0d8vb_go!#Cse8f!soj7rg!so$!#I&_6region00K!slg1!#mO@mod!#6973no!#8d<=mod_pos!#]z$!sMAneg!sM25!#65$PreOmega1Z;div_0_r_ext!sL>mod!sL'!#[kJ4!#Yj=Z!#Az7!#YF27!#U275False!#Mja7flat_ok!#L}<s!#Q<Z!xr'sok!t/@fs!#7;c8!{Y&!|JW!#We,6acc_in!ska<rng_acc_litZ!#GjD4!urY7!ur%F7accs_ok!sla8run_accs!#Jgb4J6BA=IbA_DistSym2a5dsT_C!xPc4RV!#|gW!sk0;entry_state!zN<6length!voa<symexF!#n4$!#6A_9sym!u$%!#PoZ!#>D36!snj<!snj4!snj@!#S?F5aluop07!#;d`s!y`$!#BvZ!xI5!#7k`3run!#8T`reg!#3L\!v3+_reg!#@Mdchange!#d%c7sr_pins!uJ`5sr_i!#;Fainv!vyc4s_pc!sh`9mem!#Lo^!v-+_log!#op72ex!#J^-!#Ux1!#zS$!yuar_ge!u5Z!#32-zaluC3!#pz$7tactics<f_equal_hel!#f|V!$9=/zalu_srl!#WZ%!u#c6szwrap!v[]Aux>!sj%32!tb_!|j,:!#mm$_sub!#>pu7dist_B2!t%v4ds_E".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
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
Local Ltac ls_side TAB :=
  rewrite ?Z.mod_small by lia;
  lazymatch goal with
  | |- exists bs, rdn _ _ (zw _) 1 = Some bs /\ bytes_le_to_Z bs = code_op _ =>
      apply (ctab_read_op s6a_segs _ _ _ _ _ _ TAB); lia
  | |- exists bs, rdn _ _ (zw _) 2 = Some bs /\ bytes_le_to_Z bs = code_val _ =>
      apply (ctab_read_val s6a_segs _ _ _ _ _ _ TAB); lia
  end.
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.

Definition dist_P2 : Z := (addr! (AddrA.f_inflateBack + 0x1d44)).   (* the second level's pull *)
Definition ds_R2 : Z := (addr! (AddrA.f_inflateBack + 0x1d38)).     (* in()'s return there *)
Definition dsP2_C : cfg := CFG [] [] [] [dist_P2] [].
Definition dsI2_C : cfg := CFG [] [] [ELit AddrA.f_ib_in] [AddrA.f_ib_in] [].
Definition dsN2_C : cfg := CFG [] [] [] [pcb_innull2] [].

Lemma ds_R2_ret : ret_ok (zw ds_R2).
Proof. unfold ds_R2, ret_ok, v_jalr, jalr_tgtZ. apply bv_eq. vm_compute. reflexivity. Qed.

Lemma ds_have2 : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (have : Z),
  getr R 21 = zw have -> 0 < have < 2 ^ 31 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw dist_H2) M s6a_rom) (mkst R' (zw dist_P2) M s6a_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros RNG M R have H21 Hhv. unfold dist_H2, dist_P2. symex_pc_lit.
  symexF_open s6a_segs dsP2_C 5%nat [true] (@nil (option expr)) [(21, EVar 32%nat)] [(32%nat, 2^31)]
    NoRegions [have] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1d20))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DV2" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  intros q. first [exact (Hfr q) | apply Hfr; reflexivity].
Qed.

Lemma ds_call2 : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA NF CP val : Z),
  getr R 9 = zw FA -> getr R 21 = zw 0 -> getr R 23 = zw (NF + 32) -> getr R 14 = zw val ->
  0 < FA < 2 ^ 59 -> 0 < NF < 2 ^ 47 -> 0 <= CP < 2 ^ 63 -> 0 <= val < 2 ^ 16 ->
  cell s6a_segs M (FA + 432) 8 CP -> cell s6a_segs M (FA + 400) 8 AddrA.f_ib_in -> rng RNG FA 472 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw dist_H2) M s6a_rom) (mkst R' (zw AddrA.f_ib_in) M s6a_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (NF + 32) /\ getr R' 1 = zw ds_R2 /\ getr R' 21 = zw val
    /\ (forall q, reg_in q [1; 10; 11; 12; 21]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA NF CP val H9 H21 H23 H14 HFA HNF HC Hv C392 C432 Rf. unfold dist_H2. symex_pc_lit.
  symexF_open s6a_segs dsI2_C 10%nat [false] [RVal (EVar 35%nat); RVal (ELit AddrA.f_ib_in)]
    [(9, EVar 32%nat); (21, ELit 0); (23, EVar 33%nat); (14, EVar 34%nat)]
    [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^16); (35%nat, 2^63)]
    NoRegions [FA; NF + 32; val; CP] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1d20))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DC2" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; unfold ds_R2; reflexivity|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity | fr_done Hfr].
Qed.

Lemma ds_ret2_ok : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (n val : Z),
  getr R 10 = zw n -> getr R 21 = zw val -> 0 < n < 2 ^ 31 -> 0 <= val < 2 ^ 16 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw ds_R2) M s6a_rom) (mkst R' (zw dist_P2) M s6a_rom)
    /\ getr R' 21 = zw n /\ getr R' 14 = zw val
    /\ (forall q, reg_in q [14; 21]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R n val H10 H21 Hn Hv. unfold ds_R2, dist_P2. symex_pc_lit.
  symexF_open s6a_segs dsP2_C 5%nat [false] (@nil (option expr)) [(10, EVar 32%nat); (21, EVar 33%nat)]
    [(32%nat, 2^31); (33%nat, 2^16)] NoRegions [n; val] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1d38))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DO2" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (14%bv : reg) as A; rewrite A; reflexivity | fr_done Hfr].
Qed.

Lemma ds_ret2_null : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw ds_R2) M s6a_rom) (mkst R' (zw pcb_innull2) M s6a_rom)
    /\ (forall q, reg_in q [14; 21]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R H10. unfold ds_R2, pcb_innull2. symex_pc_lit.
  symexF_open s6a_segs dsN2_C 5%nat [true] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1d38))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DN2" G end.
  exists R'. split; [symex_pc_lit; exact Hms | fr_done Hfr].
Qed.

Section AtB2.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S D n j lb1 hold bits ZP S4 left : Z) (tab : Z -> Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H10 : getr R 10 = zw (D + 4 * j).
  Hypothesis H12 : getr R 12 = zw (code_bits (tab j)).
  Hypothesis H19 : getr R 24 = zw lb1.
  Hypothesis H26 : getr R 27 = zw hold.
  Hypothesis H18 : getr R 18 = zw bits.
  Hypothesis H24 : getr R 25 = zw SHB.
  Hypothesis H22 : getr R 22 = zw S4.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HD : 0 < D.
  Hypothesis HDn : D + 4 * n <= 2 ^ 47.
  Hypothesis Hj : 0 <= j < n.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hlb1 : 0 <= lb1.
  Hypothesis Hb : lb1 + code_bits (tab j) <= bits < 64.
  Hypothesis HZP : 0 <= ZP < 2 ^ 63.
  Hypothesis HS4 : 0 <= S4 < 2 ^ 64.
  Hypothesis Hl : 0 <= left < 2 ^ 31.
  Hypothesis AmD : LayoutA.amem_rng D (4 * n).
  Hypothesis ZD : shz0 s6a_segs M D (4 * n).
  Hypothesis TAB : cells s6a_segs M D 4 4 n tab.
  Hypothesis C264 : cell s6a_segs M (FA + 264) 8 ZP.
  Hypothesis C400 : cell s6a_segs M (FA + 392) 8 left.
  Hypothesis C400f : cell s6a_segs M (FA + 400) 8 AddrA.f_ib_in.
  Hypothesis Rf : rng RNG FA 472.
  Hypothesis RD : rng RNG D (4 * n).
  Hypothesis RDsh : rng RNG (D / 2 ^ 3 + 2147450880) ((D + 4 * n - 1) / 2 ^ 3 - D / 2 ^ 3 + 1).

  Lemma ds_end2 :
    exists R', mstepsF s6a_segs RNG (mkst R (zw dist_B2) M s6a_rom) (mkst R' (zw ds_E) M s6a_rom)
      /\ getr R' 27 = zw (hold / 2 ^ lb1 / 2 ^ code_bits (tab j)) /\ getr R' 18 = zw (bits - lb1 - code_bits (tab j))
      /\ getr R' 14 = zw (code_val (tab j)) /\ getr R' 13 = zw (code_op (tab j))
      /\ getr R' 11 = zw (Z.land (code_op (tab j)) 64) /\ getr R' 22 = zw ZP /\ getr R' 19 = zw left
      /\ getr R' 26 = zw AddrA.f_ib_in /\ getr R' 20 = zw S4
      /\ (forall q, reg_in q [10; 11; 13; 14; 18; 26; 19; 20; 22; 27]%bv = false -> getr R' q = getr R q).
  Proof using H9 H10 H12 H19 H26 H18 H24 H22 HFA HD HDn Hj Hh Hlb1 Hb HZP HS4 Hl AmD ZD TAB C264 C400 C400f Rf RD RDsh.
    ltac2:(KReplay.run1z (kr_t_IbA_DistSym2b ()) [] "#3\Lp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000p,3tabp,1jO1O1g001?S10g001ZS11g0026S12g002T!sQ1S13O2S14g003nS15Q13g004JS16g004hS17Q!s%7g005MS18!sj%9O1S1:O1S1;O1S1<O1S1=!sA%>O1S1?O2S1@O2g0062!tO1Q10Q11Q!tk$7@!tk3AO2S1BQ15Q1AQ16Q!t\:Q1>O1!s$1S1CO1S1DO2S1EO2S1Fg008Y!tK=9f!tK3GO2S1H!tK$GQ!u:%IO2S1Jg00;>S1K!sb+;YS1Lp,4holdg00<6S1M!t}'!vA&Np,3lb1O2S1OO2S1PO2S1Q!t'$PQ1MQ1N!sW$=O1S1RO2S1SO2S1Tg00<S!t$&Q1Og00=4S1U!sU%g00=\S1V!t3+WO2S1X!s{$2Q1NO2S1Y!ts%Q1WO2!s?'!t<%!sS$ZO2S1[pB1000S1\!s/']!s\'!sj$^g00>AS1_g00>]S1`!sf%f1O3pB0000i202HapB0120S1aQ1^Q1_!si'!t1$b!t$%pB1!sI$cQ!u:'Q1V!s%1!uA&dO1S1eO1S1fO1S1gO1S1hO2S1iQ!uJ,h!uJ3!sH$jO2!u>'k!s/'l!tb'!u2%h!u2,!u+'m!u+1!sk+!u%'n!u%:!xQ,oO1S1p!s2%qO1S1rO2S1s!t~-r!t~3!sH$t!t~,u!s/'v!t~1r!t~5w!t~1t!t~3x!t~47Q!vt%y!tq%zO1S1{O2S1|!tq-{!tq3!sH$}!tq,~!s/&20!tq1{!tq421!tq1}!tq222!tq-fO1S23O2S24!t\,23!t\2!sH%5!t\+26!s/'7!t\023!t\58!t\0!sk,!t\'9!t\'RO2S2:!v2-R!tT,S!tI,;!s/'<!v#1R!tI5=!v#1!sk->!tL'?g00?AS2@g00@2S2Ag00@OS2Bp,1Dg00@lS2C!vH$9O1S2Dp,1nO2S2EO2S2F!s?$8O1O2S2G!}%%2H!u`'GO2Q1b!tK'LQ!sH+I!uy-!t\$JQ2@p,1D!sF&!#57%p,1DO2S2L!sl/!sM-M!sm3Np,2Hj!#6['p,1jO2S2OQ15p,1j!u1'PO2S2QQ10Q2OQ2P!sS'4holdO2S2Rf!s@&p,2Hh!sN$R!si$!#5d%SO2S2!s'$T!sC&2SQ!s\%RQ2Sp,3HZP!tT-2Z!t@$U!sj$2ZP!~C$S2VO2S2W!sh$UQ2V!sh&UQ2Vp,3HS4!sh/S4O2S2X!sh%S4!tR&YO2S2Z!sh$XQ2Y!sh&XQ2Yp,2Hl!sg-4leftO2S2[!u?%left!zI$S2\O2S2]!sk$[Q2\!sk&[Q2\fLg00AIS2^g00AcS2_g00BIS2`!wQ$NO2O2Q1YeS2aO1S2bQ2;fOQ!s3%cQ26fR!s3&dQ1~fU!s3&eQ1ufX!s3&fQ1kf[!s3&gQ1\g00BjS2hQ2hg00CHS2ig00ChS2jO1g00DTS2kQ!s3&E4S2lQ2hQ!s+$g00ERS2mQ2hf2O2S2nf2g00F0S2oQ2hO1O4f1Q!s2+S2pg00FNS2q!s8$g00FlS2rg00GPS2s!s;'H;S2tg00HZS2uQ2ug00I:S2vg00IZS2wQ!sQ&Q2tQ!sG$Q!sB$J>S2x!td%JiS2yQ2hQ1!te$zg00KLS2{g00L3S2|!sA$8O2S2}O4g00LVS2~O7S30g00M6S31Q2uO1Q2r!t:7Q!tQ9Q!tL$Q!t<$MXS32Q!t7&9O2S33O4Q!t2%4Q!t,'30O8S35O8g00N?!sz,vO2S36g00Naf0f2Q!x}$OSS37g00P3S38O2S39g00PSS3:Q!s>%mf0f2O2Q38O3dg00QY!ux%f1O3O4S3;i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5!u_$h!{R%f0O2S3<!#66$!xv$3=!s@&!s3$>!#39-pB1124!s+$5f0p,1D!~C&fGp,2HDO4i267__arith!tV$6i278__sat414!s8$7i28!s8'2!s8$8i29!s8'0!s8$9i2:!s8&08!s8$:i2;!s8'6!s8$;i2<!s8'!t$%<i2=3H14!u[$=i2>3H13!s3$>f1f0O2n20010!s#$12!s/&i2?1a!se$?i2@3H1!vP%@i2A2H8!s2$A!sd=!s_'B2H7!sR$Bi2C2H6!s2$C!s^ED2H5!sR$Di2E2H!u1%E!s^EF2H!uP%Fi2G2H!xF%G!s^EH!vP'1!s8$Hi2I!s8'!wR%Ii2J!s8'3!s8$J!vz'K!s>'5!s8$K!wL'L!s>'7!s8$L!wv'M!s>'9!s8$M!s+$9i2N!xZ'!tR%N!s+$8i2O!s>'!tF%O!s+$7!#>'$!#Hc$Q1XQ1]Q1aQ1cQ1iQ1lQ1mQ1nQ1sQ1vQ1wQ1xQ1|Q20Q21Q22Q24Q27Q28Q29Q2:Q2<Q2=Q2?Q2HQ2JQ2KQ!#;I&!#:}/Y!#:n0!#:T-!sB%!#:T,!#:/-!sC%!#:/,!#9b-!sC%!#9b+!#99-!sB%!#9D$bQ2;Q2cQ26Q2dQ1~Q2eQ1uQ2fQ1kQ2gQ1\Q2iQ2jO1Q!#8#%!#7I&Q!#7?%!#57BQ32Q!#6^%NO2S3?!#52'@Q36Q3;!w?$!wc%!y'%3!tp$!s1$!}2%!xX%!}P%!xL%:!s+$!sa%<!}7%!}0C!sR$?!||%!|vI!|p%!|jI!|d%!|^I!|X%!|RI!s+$H!s+$I!s+$!|-&!s+$K!u|-L!v6-!{b&!s+$!{V&!s+$!{J+!{>~!{>,!#@i$!#R<%3A!{L=!sB%!{L:!sC%!{L:!sC%!{L9!sB%!{LMh!{O5mQ2hf!u4$B!{T,!#=|830!#=?/!{@;!xc$4Q2hQ3<!#;=%!t-$C!#;7-f0!vU%p,4H!v\$!sb$!{q~!{q~!{q~!{qgO4S3DO4g00R8Q1P!#Jb+g00R]!#YW+!s0'3DQ3D!#O[&OO2S3E!|\r!#9v,O2S3FQ1YQ3AQ3E!#M\%3G!s/'H!#Pn-!sX%!#Pq33I!#Pq0!u%$J!#R?/3K!}x&-0!#C/%!s%-g00SIS3LQ2jg00SiS3Mg00TUS3N!sD%U>S3O!s1&gS3PQ2h!#_w?!s%~!s%@C!#a?2!s$1S3Q!sGA!sK%R!s?;SO1S3T!s4'U!s,%VO2S3WQ!v>'VP!s-%W9!s-&ZS3X!vN'8O1O2Q18Q!s9&2O2O4O2g00X;S3Y!sX%XdS3ZQ!s%1g00YCS3[!tA%\O1S3]O1S3^O1S3_O1S3`O2S3aO3O3Q!w|$!t_%Q!s{$!sj$`O1S3bO2S3c!sH1a!sK'^O2S3dO3Q3dO3S3e!sq3!xe%NO2S3f!s:'c!sc'[O2S3g!tN5!v8&Q3gQ3e!sE%!s?5!s^$!s$'g00YbS3hO2!#7R&O3!#7T+!#Py+!s+'mQ2hf6O2S3if6!#Pi+f2!sA&4O2S3j!#Q-$!sX-3O2S3kf6!s5&5O2S3lO4O4!#8SB!#8j:@Q!#P2`Q2{!#P,&:O2!#Av'm!s},!#BaE!sf%!#bu%2S3n!sn+oO8O8!tqD!u0\!#Cx'!t1Bg00ZN!s?7O5!u_L2{g00[2S3p!yW$?g00[US3q!#j`$3rO3S3s!t]&!ulG3o!sHDm!uME\3S3t!#>u9g00\WS3u!sE7f8O6S3vO7S3w!tVDt!ypbdO2S3x!y'+y!saA3x!yk1!#kh'3zO2S3{!w&'7!{ac!t4,oO2S3|!to+}!y'J}!y'%];S3~!u0$nQ2}O3!xs-!s$,!#C=@!s+$5i2P4__x!s:%Pi2Q4__x!sB%Qi2R4__x!#Sj$Ri2S4__x!#TL$Si2T4__p!#UF$T!#<\7!#h&'f6O2S40!#Xt%3O2S41!#Xg-Q1^Q2!#Xy%Q41!s[&8O2S42!#b5'f4O2S43f:O!s:-9O2S44Q15f9f8!#aX$5!sb+5Q11f7Q2Cf8f7O2!#f>0!s+D!#ZI'!s+$P!s+$Q!s+$R!s+$S!s+$Tf0!#I_$lb1!#ft&!#g[$!#BC&f3f5fA!#F{%p,2Hhp,2Hj!#[8$>!wW$!#G2$!#D:qi2U!#Ui&!#Vq$Ui2V!s8'!t@%V!s+$GO5!#C{T!#Co-!#D/-!#MY>2S!#MK<!sB%!#MK9!sC%!#MK9!sC%!#MK8!sB%!#MK'6Q2cQ2;!#MK?!#MN5p!#;oC!}hB32Q!#7M'S46!#5RC!#dT+46O8S47!~%I!}+'5f0!#ky$48Q3=Q15f!#qD-!#bjBF!#bj%!t-$!#Nd~!#Nd~!#Nd~!#Ndd5O!#p}$QQ1TO2S49g00]^S4:g00^<S4;f0O1Q4;f!$'C%3:Q4;f2O1!t|$3Q3:!#Gg$^_S4<f3f2O2Q!s/$1O2O3S4=!#6I%!sN$Q4<f2f1!sI%2f0O2!sh%4;f3O1!sA$3!#NB%4>Q4=!sB&4O1!t$$!sB&g00_If2!tO%f0!vO0!s-%0i2W2b!#dz$Wi2X2b!#8j$Xi2Y1n!s1$YS4?Q4!t,$!uW-4!#xl$W!s+$X!s+$YS4@f0Q3rg00_mS4AQ3r!#NF,!#~#'!s/+!s>/!sA2oO1S4B!#LR34!#MY5S4Dg00`PS4EO3S4Fg00`lS4GQ4DO1S4HQ2^!vo$DO2!vz+Q3rQ4F!v|$!s1$HO2O3d!|M&GS4I!vn%Q3rO1S4JQ!uB%4DQ4Eg00b0S4K!s7%O2dO3Q4HO3S4Lg00bSS4MQ4JQ4FQ4Jg00boS4Ng00cIQ3q!uN&OQ4JO2S4PQ4PQ10g00d5S4Qg00e=S4Rp,3RNGg00fQS4Sp,2fxp,1Rf1p,1Mg00gRS4TO5Q!sB&f0Q4G!w-4!vq-!vS9UO1S4Vp,1MQ4T!{C'3:!u+%heS4Wf0Q4AQ4O!$',+3zO1S4X!sg%YQ!w7%ZO2!tO$L!$2L,3O2O2S4[O1S4\O3!t%+Q!s|2!t}%9O1S4]O1S4^O1S4_!t#&`!t#%2AQ2Ap,4bits!#W:&!t0$S4aO1S4b!t->yO1S4c!sv&d!tw&AO1S4e!s\=4XO1S4f!s\&g!s\&GO1S4h!t:>pO1S4i!s\&j!s\$g00ifQ1GQ1RO2O1S4k!v&A!$0o$4l!sk&m!sk$!#~[$1!s`>VQ4]!s`%n!s`&o!s`&!#}j$!sb?7Q!x>'p!sb&q!ug&6!}W:!s82!s%'4^!y|5!s$1S4!|\$s!t\ABO1S4tO1S4u!t_&v!u}'S4!uA$4;Q4OO1S4wQ!#yA&jDS4xf0Q3LQ4w!x8-!ss$y!sn&z!sE'j!s/'g!s/'d!s/'`!s/'q!s/'o!s/'v!s/'m!s/'ZQ2iQ4wO1S4{O3S4|!#U~-!s$%S4}O2g00kKS4~O3S5!uo-!#8-%W!~;%O2S51O3S5!#>0%i2Z1qpB112ZO2!s$3S53O2i2[2R'pB012[O2i2\1b!s3$\Q4?Q!#71%!#4h&U!uz%54Q4V!#5g&U!#5g154!#5g+V!#5g055!u,'!su,Q!#5Z%U!#5Z%VO3S56Q!#5U$54!sT$NQ!#5;&Q4QQ!#51&Q!#5+,Q4F!#42'S57!#5'+!#5E$!#4J&53O2!u`'!u[%g00kkS58g00lLS59g00mTS5:!t4$1Mg00nZp,1Rg00o!uf$3LQ2hp,2FA!s1%Q!$4-$Q2CQ2D!$1~$O2S5;!sD&13!sX'3lb1!s2'!#eX%!s3&bits!sU'A!t/+ZP!sG+left!sG'2!s/'G!sP+S4Q2iQ2hO1!yP5!yV&5<g010;S5=O3g011BS5>g012ES5?O4S5@O3S5Ag013IS5Bg014QS5Cg015Yg016aS5DQ!#`>3!s%abO1S5EO1S5FO1S5GO1S5HO1S5IO1S5JO1S5KO1S5LO1S5MO1S5NO1S5OO1S5PO1S5QO1S5RO1S5SO1S5TO1S5UO1S5VO1S5WO1S5XO1S5YO1S5ZO1S5[O1S5\O1S5]O1S5^O1S5_g017iS5`Q1N!#c?$WO2S5a!#fyTV!s%@g!#5-B!s$3S5b!s,%c!vM$[O1Q5`Q12O1O4S5!yT$59g0191Q4~g01:9!sF'!sN/e!sN%Q5BQ5CQ5_!uU&fQ!s}9g!sU-_Q1NQ3\Q!xi5!vX%hO1S5iO1S5jO1S5kO1S5lO1S5mO4S5n!sp-DQ!w7%o!vs1VQ1;!uf/pQ5E!t<&!so%qO1S5rO4S5s!st-!sl5!s/$3zO1S5tO1S5u!s|/v!s|-!sw$wO1S5xO4S5y!s|=!t#$!st%z!st/{!st$`Q4rO1S5|O4S5}!sl'e!v[12!w#,!v`'!tJ%~O1S60O1S61O4S62Q2iQ59O1O3S63O3S64O3S65O3S66O3S67O3S68O3S69O3S6:g01:kS6;!#4R%!#4,$EQ2BQ5;!#i1$6<p,2ZDQ2@!#rV+O2S6=Q2RQ3JQ1Q!#Ov-S6>!#U[q3FQ3HQ3IQ!#qH'!#Ug4L!#Ug=L!#Ug>L!#Ug>L!#Ug=L!#Ug&fK!$=^$6?Q3G!#|;+2;Q2eQ1~Q2fQ1uQ2gQ1kf^!sQ&@!#|H9!#|>D!#aMF}!#Ux&6A!#|kQ!#^2$0O2S6BQ!#|k41D!#U%$!#|g-!#[A$!#U/@J!t0$!#U/~!#U/~!#U/~!#U/9!s+$U!s+$Vi2]!#_S&!s>%]S6CQ6=Q!|w~!|w<!#}x$2EO2S6D!}&=!sB%!}&:!sC%!}&:!sC%!}&9!sB%!s1%!|{EQ!|t,!s%13LQ2jQ3M!#wQ52DO2S6E!#wH&_O2S6FO3S6G!sS06E!#x?$6H!#w/%Q!#vzL!#vk$f2Q3lO4!#v|/!sU'!#va$!s1%jf6Q3iO4!#vdG!#o9Kp!#v'+6I!#nG`!sw%eO2S6J!#4'/!#x%e6J!tt+K!#w,}!#pI'6L!#y/T5tO2S6M!si+N!#v:D!t5/!#f6C!tWF!#qu$!$>I$!{#%O!#r$:!#f{F!s+$P!s+$Q!s+$R!s+$SQ2!#qM41!#q=&6PQ15f6f1O2!s<&7O2S6Q!s3&5O2S6RQ45!#>b&SQ!#q|'6O2S6T!#3`&CQ2D!s9%U!#puK!#poCf0p,1j!#pX+!#pt'Dp,1nfHfLfMf7!#ph,DO!#7e$!#;%~!#;%~!#;%~!#;%u!s+$]S6V!#:u&!$c,'!#Gc$eO1O1S6WO1S6XO2S6Y!$ad+6X!$c:1!sH%ZO2S6!$k/&6!$k/&6]!$ar/6X!$8#36^!$8#/6Z!$c=16_!#<c~!#<c91Q2F!tY$S6`!#<c=`!#<c>`!#<c>`!#<c=`!#<cTfa!#Ff%aQ6!#uc;!#;U$n!$]2/6b!#;'^g01<@S6c!t#$}!#5n%6OQ3nO3O3S6dQ2{Q!$/$&Q3qQ1q!#M>$e!#:R3!#6t>!sn56WO1!#6n,!#vaN1Q2Bf0!#5N%1O2O2S6fQ1t!#6F$2Bf1!sB&2O2O!zN4!#vv-n!#4~$3HDnO!$T%$6i2^!#Di&!}2%^!|~-!#4~~!#4~~!#4~~!#4~o!s+$^i2_!wJ'!sb%_S6g!#I5~!#I5?0Q11p,1DQ6<O2S6hQ15Q6<Q2F!z8%i!#3d=i!#3d>i!#3d>i!#3d=i!#IIlg01<cS6jQ3g!#IT,gQ3a!#Ho%S6kO!#cx$jQ!sM56F!sM&!#I@-S6lO3S6m!#IHE6Q3lO4S6nf2Q3jO4S6of1!sP;iO4S6pf3!#5R+O4S6q!#IYe!#Eb,r!#HR_3n!$8r,!$9}%2S6!$,U'6t!#IYe!$Ad+6u!#IY}!$;}&S6v!#IYT4XO2S6w!#8,'S6x!#IYCv!sHD!#Z9,!$?HV}!xZ$cQ!#:-$3?O3S6y!u\+z!#:`AyQ32Q!#;o46s!#;o$!$?L+!#J[}43Q15f!#J]%|Q6P!#J1+9O2S6}!#C:&~Q6!%1/$!#Jf$70!#4u$f6Q2BQ2Bf6!#;h%7O2O2S71!#c<$7!s3$3Q15Q72!sM/8O2S74O2S75!$<yM!#K&E!#J~5n!$<x%D!#K&8S7!#K#$!#K,~!#K,~!#K,~!#K,{O:Q4NQ2kQ4;Q3qQ1:!#kT%77Q77Q10Q3:g01=OS78Q77O1S79g01>1S7!#wn&Q4GQ2Bg01?1S7;Q5@Q5aO2S7<Q5cO2S7=O1S7>!#kw&O4g01@5Q77f0O2S7?!$66+1@WS7@f0O1Q!sn&!#pK%2S7AO3S7BO2i2`2bs!v_$`O2eQ!#yD'!sV$dO4eQ58Q59Q5AQ5eQ69!#|9%12!#|9'7AQ7AO3!sb3eO4eS7C!se-gQ68Q!#ly35;!#ln$6CQ6VQ!#@K~!#@KJ5;O2S7DQ15Q5;!#@K&7E!#@K<!sB%!#@K9!sC%!#@K9!sC%!#@K8!sB%!#bnr6GQ3g!#b1&6lO3S7F!#?e'!#>aD!#>4D!#=OD!#<zD!#;I~!#;IPd!#;;&7G!#NuC32Q!#:z~!#:z/!#:q$!#:[$!#:Q,7!~;$HQ15Q71Q!#9ypQ!#9E~!#9E~!#9E~!#9E~!#9E+!#93,Q79Q!#8y1!#8+&fO2S7I!#8t%JO1S7K!#8t+Q7?O3Q7B!$2k%!#8;5g!#8;0nQ67g01AT!#7V,!#?Z$!%M-&Q6<p,3TAB!#7Y~!#7Y>2Q!#7:<!sB%!#}-:Q!#7:=!sC%!#}-9Q!#7:e!#]A8!#qv2jO4S7L!#OJ93!#r>$5!#OG-!$Tlf!#MF'7M!#m\C0!#7l~!#7l&!$af,!$eb;Q7M!#6m-!#6kX!wl315f0f1O2Q3CQ6R!#J?%7O2S7N!#61$Q40Q6!z/$!sE$f5f6!#6lG!#6f=!#I[%!#mT-p,1j!#IR5!#3T$!#mV~!#mV~!#mV~!#mV|7O!#5>~!#5>>!#H6$6<Q6<O3S7P!#E`=P!#E`>P!#E`>P!#E`=P!#5L\!#5C1!#kI-!#VB@g01BaS7QQ!#Vw'!#ioM!vP%2BQ6f!#T^%RQ7RO3!}6/!#w]$!%R,%7S!sr$!#@j~!#@j~!#@j~!#@j~!#@jK_O2S7T!%R=$1S7UQ3\!#@b&!#Q<%!#RG/mO2O3!#@y<n!#@y0sQ66g01CHS7V!sM'2B!$Lg$5pO2S7WQ5Ep,2ZP!s'&4C264g01DRS7X!$L2'!z7'!s4$f0O3i2a1z!tS$a!#3B~!#3BC!u1,O3S7!%EP=7!%EP>7!%EP>7!%EP=7Y!#3FY!$?f=!#@[A7Q!$2J-!#3>>S7Z!x#+f0f0!#3'&S7[f0!$\8%!sV$!~z~!~z~!~z~!~z~]g01E0S7\!%`%%!%fm$!%cx$:O1S7!sG$PS7^Q5EO1S7!~~$`O2S7aO2g01F0S7b!sc%7ag01FSS7c!{1&!%a#&7aO2S7d!$|V$!%a?-!t<'7]Q7]O2S7eO2S7fO2S7gO2S7hg01G>S7iQ2UQ7d!s+$gg01GgS7j!|0$UQ2^p-0Q2UO2O3g01HMS7k!#E1'!z%$i2b1x!w:$b!s9%!#`C$I2Q15!wK%O1i2c1y!sJ$c!sP%S7l!~',!#_r$!zb%2Q7aQ7fg01IPS7mQ!#FM12hQ1M!tE$!t@&!s19!sJ$!s%$^!t\%J6S7n!tj+JYS7oQ1M!tm&4O2i2d1m!sc$d!s+$YQ1N!v\$!#a\$NO2Q7`Q7eQ!ta82C!taE!sJ$!ta+Q!t\'Q7oQ!{k'O4!#89%!tR'!x#$!sW'!x0$pQ7_Q!yL$K=g01KbS7q!tV,7^Q7^!tN:7q!so'^f0O1!t8&bQ5E!t5$pO<OBOBS7rO<O6!#84~!#84+!$40%!zU%!%sX,7e!$3s'7f!#KQ&S7t!s/'u!$3e/7e!$3e37v!$3e/!sk,pB1!sF$w!#9W47h!#9E=h!#9E>h!#9E>h!#9E=h!#9E&fJ!$2$$7xQ7tfN!s3&yQ3GQ2dQ26Q2eQ2;Q2fQ1~Q2gQ1uQ6@Q1kQ6a!#TGQ7Lf5Q3k!%>s-!#T?/5!#T?3S7zO4S7{!#TEf!$2s-g!$2',S7|!#TUer!#Tw~!#Tw'4!#TwE46O7S7}O8O8S7~!#T}$S80!#U&n!%rE$81!#U-%!$Cq$!#Tv$40Q15f6Q1S!#TwDS82!#U$M!$C]32ZPfCfDfI!#U-1!uY%!#?P$!$5dF!#<^$I!ue$!$5d~!$5d~!$5d~!$5dQ!s+$_O4O3O6O8!#KdLoO2S83!#JJ$84O1S85Q5E!#Kg>r!#Kg@s!#Kg0yQ65Q!#Kb5vO2S86Q5E!$pG%!s,,C400Q!#Ka%!%yN%!#Kc'!s6$!#Fg$!#K`~!#K`I!u//O3S87!#9E<!sB%!#9E9!sC%!#9E9!sC%!#9E8!sB%!#KdQ7ZQ!#J>$!$~n%!yP$!#J@~!#J@~!#J@~!#J@{Q7\!{A'7aO2Q7b!s5,Q!#Ib%!&&6-7aO2S88!#Id%!s@0fO2S89O2S8:Q7iQ2[Q88!s+$9Q7j!y1$[!#IF&[O2O3Q!#IA2!v6$bQ15Q7l!{81!#Hq&!y=%!#Hs%Q!#D[~!#D[37sQ7uQ7vQ!#CD68:!|}>:!|}?:!|}?:!|}>:!|}+7xQ7tQ!#C6k!#BJtf!#BJ-8;!#@P'!#?yq25O2S8<Q!#?:`!#7}$9f:!#?<~!#?<~!#?<~!#?<~!#?<s83Q5vO2O1S8=!#?-Ax!#?-@y!#?-0}Q64!#?-6{O2S8>Q5EQ4rQ4rp,5C400f!#?#$Q4rQ!#jq'4r!#>w~!#>wM!tx%O3S8?!#4p=?!#4p>?!#4p>?!#4p=?!#>oU!&&,`y!uh%O2S8@Q7QQ8@!#cbA!ts$!s1$!#?{h1!~ON1!~ON1!~ON1!~ON1!#?{~!#?{?Q4r!#?w&!s1%!#?s%!#YI$!x2%AQ15!sN'S8B!#?z$!s<,fO2S8CO2S8DQ7iQ8AQ8B!s+$CQ7j!s/$A!#?v%8A!#?vC!|7%!%?h&r!#?j~!#?jZ!$}A=8!$}A>8!$}A>8!$}A=8D!#?j\!}~B!%kW\!~2,!sS@8@!%^f/!~a>!yj/!#Wz$!~q0!#>Hh!~w~!~w~!~w~!~w9!s+$!#>HX{!#>H$E!#>HA|!#>H@}!$NI33Q!$Mt-!%<I+!#>4%5;Q2h!tqBf1O1!$>a2!tj01G!tb/!s-$ag01LA!$>S<5;!$>S%!$0>~!$0>F5;Q5;O3S8F!#4M=F!#4M>F!#4M>F!#4M=Ff!#{vX!$0>]dQ7Q!$Ku+!$09S6fQ6f!$0-0Q!$/z~!$/z~!$/z~!$/z~!$/z%!%FZ%2O2S8Gg01MMQ5;O1S8HO6!#cYFT!sb&IO1S8J!~=@!#4%$61!#4%?62O4eg01MnS8K!#3t$O2O6!s$3g01NOS8L!s`-!%JA%dQ6:O3O4S8MeQ8Mg01OV!#4d%!sH%62!%Ju3!%K/'!%K~'!%M,'!%N+'g!s\4d!%J}+!%Um38Nf0O4Q!to08NO4S8OeQ8OQ1KQ!%\V&!%Y\$!%^Q']O1S8PQ4EO3O2S8Q!%_A$FA!%a\2!s]%zO2S8RQ4G!w|$O3S8S!sK5!t&'5tO1S8T!t&+UQ4GQ13!s^%V!s^>uO1S8W!s^+X!tb$3lb1!sa%Y!sa5ZO2S8Z!%cj$hold!sO%[!sO5`O2S8\!sO%bits!sO%]!t[>zO1S8^!t[+_!us$c!s^%`!s^5mO2S8a!%c#-S8bQ1_O2S8cO2S8dO2S8eO2S8fO2S8gO2S8hO2p,2H9Q1KQ8SQ8hp,3H10!s5$VQ8g!s5$2!s5$YQ8f!s5$!sS%[Q8ep,3H26!s5$]Q8d!sD$8!s5$`Q8c!sD$4!s5$bQ1_!s5$2Q4E!%@g$!s$,!uA,!xs$Q83!xq1!xe%7T!s<2!xC$!#=|%DQ5hO1S8iO2!sL2X!sL1iO1S8j!sL4Z!sL1jO1S8k!sL4\!sL1kO1S8l!sL4_!sL-`!ww$S8m!sL4a!sr03ZQ60O1S8nO1S8o!sT'_O!%eE28peQ8peg01PdQ5@!xh$3Lg01QlS8q!$,e$RLS8rO2S8sg01STS8tQ2hQ8rQ8PQ5oO4Q3LQ8sQ!s=+4yQ5_!s=58TQ8i!s=6WQ8j!sk6YQ8k!s=6_Q8l!sk6^Q8m!sT6lQ8oO4Q2iQ8!|/$!#3s2uO3S8veQ8vQ1KQ!&mJ,FAO2S8w!$3s$FAQ1}O2S8x!&1c%!#Pu&5;O2S8y!$hQ%!&~O+7!~X&!}$${O2S8|O2S8!sj$~!sh'4Q15Q13!&ti$90O2S9!'$j$0Q3A!tG$!&]}$!sE$2O2S9!x^$!#AN$!ty,!~[%2S94!#k2$bits!s[&5O2S96!sR$F!sa$!#Al$]!u:01!t%$7Q6[O2S98!s?$J!sN$Z!~K%99O2S9:O2S9;O2S9<O2S9=O2S9>O2S9?O2S9@O2S9AO2S9BO!~<%wQ8x!#E/~!#E/>8w!#Dy=w!#Dy>w!#Dy>w!#Dy=w!#DyT!&9[&!%Z\S!#RZ96AQ!&@793O6S9CO7S9D!$+L+!#jzH!&;Q&10Q6Bf1O2S9E!%Zr1!s+$Tf0Q8x!|:$p,3HFAO3S9F!su$!#wU~!#wU~!#wU~!#wU|!}%B!|u-!}5/!}%ex!}%>x!}%?x!}%?x!}%>x!}%Bu!#\K,!}%z9C!#uBSzO!#uB,9GO7S9H!}K+9G!}KRf1!$6+%}O2O2S9IQ15f1!'1+2!}Y,15!#:}+!}c2!zM%!#PT~!#PT~!#PT~!#PT|!#FK$~Q9B!s/$yQ8}!#;z~!#;z?y!}w>y!}w?y!}w?y!}w>y!#Yu\!s%'!%%l2H!%Bh&!&^}'[O1O2S9K!%e:[5Q3jO4f2!$E,&7z!$qzD!$C2E!%&;~!%&;6!#j8E!#],'!$q[r6PQ3>Q43Q!$qK&S9L!$qd+4O2S9M!#Ed%2Bf5Q6U!$qYi!$'C0!%<2&!$q\~!$q\~!$q\~!$q\~!$q\69N!%`4/8{O2S9O!$S&+8!'Ei+8|!$S&'9P!s/'Q!$S&/8!'E^49R!$S&/!sk,!y7$0S9S!#6b~!#6b9}!#6b=}!#6b>}!#6b>}!#6b=}!#6bU6aQ9P!}z3!%9Y8!#6k-\O2S9TQ3gO3S9U!#6i3S9V!#6l1!%R9;3!%R9$9W!%u0-O4S9X!#6wd!#5^?!%Qd$!%r&+9Y!#7L~!#7L&!#mH@!%bg4|O3S9ZO3Q2{Q!%bT'S9[!#8\j!%;&$!#F4-8!#F4-!%;8~!%;8$!%r6$1Q2Bf4Q6UO!'RH$S9\Q70Q!%;:$!~-0!#8u[!s+$!%N3BIfMf8!#9#'3HDnp!%r;3!%dA~!%dA~!%dA~!%dA~!#}{,Q1KQ91Q9AQ1KQ14Q90!%Jy~!%Jy?4!#8,<!sB%!#8,9!sC%!#8,9!sC%!#8,8!sB%!#\e~!#\eD30Q9C!%o\,!#\GJS9]!#\J+3<!%7'%!#Ql4S9^f0Q1@Q13fj!%nR&!x}-!#\A~!#\A~!#\A~!#\A~!#\A3!|]{90!|]=!sB%!|]:!sC%!|]:!sC%!|]9!sB%!#QH`!#A^43d!#A^0]O2S9_Q9UO3S9`!#A^5a!#QLE2Q3iO4f6!$oS1!%m2'!s6%3lf4!#Ax-O4S9!%{cC!&73E!#@xC6NO8S9c!soC!$<tV!#AG$3{Q2}!#A9$!'%M'!#CbA!'%J$!'Kr$RO2S9!%UK'9eO7S9f!#CPd!&61K}Q32Q!tO-gO8S9h!#B4}P!#T&,iQ1!#B='f2O2f5O2Q15f5!v6&jO2Q6RQ70Q9j!sZ'k!#B?l!&h~,p,1DQ13fHf7p,2Hb!$X];!#bo~!#bo~!#bo~!#bo{93Q9@Q1KQ3AQ92!wZ&!#8T~!#8T?2!#8T=2!#8T>2!#8T>2!#8T=2!#B3\!s%1!#7p,!#6u}!$~y,!#6u$l!#6uY6vQ3vO7S9m!#7^|2}Q3{!#7^2!#6~$n!tD+!#5`h!s+$!'71943Q3C!#5i,oQ10Q43f8O2S9p!#5v+3f5O2f6!#5v$6!#5v%qO2S9rQ!#5j`!#F[$!#FX%!#5s1Q13!&6E%lb1fHf7fj!#5u%!&DC~!&DC~!&DC~!&DC~!&DC%!#5n$2TQ9?!s/$RQ2S!%d<~!%d<?R!#5g<!'{N3!#5g-!'{%3!#5g-!'z\2!#5g-!'z3+!#G=Z!%6p@4!#FC'!%6S'9s!#QDC!%5GC!#EUD!#CW,35O8S9t!#3zV!ua03<Q6PQ7!~g&S9uQ43Q9MQ43!#33R!%a\3!':-$H!#n{1!zx%!#Ro~!#Ro~!#Ro~!#Ro~!#Ro~!#Ro;!'D_~!'D_C!~Xi!~6E!'D>D!~6P47O8S9v!~6d48Q!~&+15f4!'Dp6!~1[G!~1~!~1~!~1~!~1~!~19!#Lg%6Q9>!s/$4Q95!#L`~!#L`?!#gm=9!#gm>9!#gm>9!#gm=9!#gmX!#H%8!s%%!#][I!'eZ$7O2S9wO4f8Q!'f//3kf8!s1'if5!sT&8O2S9x!&nLH!&moa!&md$!#x^'!#3~CK!#4jd!#k+:y!$Hk::O6S9y!tkE!#_R_3x!#Nr$!%eC,!t\9;O6S9z!t\-!#B2$!#O6fi2e4__x!+51$ei2f4__x!+5k$f!s+$Ti2g4__p!$ch$g!z`B!%}e$8f3O2Q44!&Im+:!#7~&Q10Q42f<!$Tb%1Q2Bf8f9!#^n$f>!s]&5Q4!#z#J!#8nC!#P-3e!s+$f!s+$T!s+$gf0Q95Q1@!&mb0Q13!#zX/D!#PX%!&Ih&!#PO'!#9],B!wA$!#pY~!#pY~!#pY~!#pY~!#pY~!#pY<5!#9I=5!#9I>5!#9I>5!#9I=5f!#z8~!#z8G9CQ9g!#49-g!$M4ZRO!'jj$f!$_5$!}|4Tf!#3#%!$_Z&3O!$_@+!#ih'2Hb!#z^~!#z^~!#z^~!#z^~!#Cb+1FQ9=!s/$BQ1E!$+Q~!$+Q?B!}?=!sB%!$+Q:B!}?>!sC%!$+Q9B!#O%U9]Q!$&T$EQ1Afi!$&T~!$&T~!$&T~!$&T~!$&T~!$&TB1!&Wg=1!&Wg>1!&Wg>1!&Wg=1E!#8y~!#8yK!#}GE!#~{%D!'9o+9{!#9V-{!#9VZD!#9V,D!#9V:B!}B~!}B~!}B~!}B~!}B0!#lm%WQ9<!s/$!{V$!#a;~!#a;>U!}V=!sB%!#a;:U!}V>!sC%!#a;9Uf!$5+d!%`RS!%zoq!#Q=&!#Q7XS9|!uH33<Q43Q!$\v$70Q6R!#OY^S9}!%y9@H!$\a~!$\a~!$\a~!$\a~!$\a4!~O'!~C/!~[/!~O|V!~O>V!~O?V!~O?V!~O>V!~ON\!%S=%!~Od!&-bD!&-@~!&-@77|O!$i@q81!#3</!$;{$j!$hzu!#3@%B!#3@~!#3@~!#3@~!#3@~!#3@6!#>}%]Q9;!s/$!|h%!#>}~!#>}=[!#3T=[!#3T>[!#3T>[!#3T=[!#>}U9|Q!#;Y<!%uX&!#;[~!#;[~!#;[~!#;[~!#;[=!{,S!zy/!{9/!{,L\!{,>\!{,?\!{,?\!{,>\!{,6;!{,$6!#G+|!&#s,!#;[~!#;[N8;!#;[s<!#;[4!,;p/!#;[m!#3B$8!#;]~!#;]~!#;]~!#;]~!#;]<98Q9:!s/$7Q6[g01T!'wj$1g01Tb!s1+UWO3Q12O4Q2^Q2_g01V<O2!#fY%JQ99!s/$HQ1I!#^w~!#^w?H!#4A<!sB%!#^w:H!#4A=!sC%!#^w9Hf!#fY]IQ1Gfh!#fY~!#fY~!#fY~!#fY~!#fY~!#fYCI!z`>I!z`?I!z`?I!z`>If!#fY~!#fYt?!#fY,!$1g-9~!#fYZ?!#fY,?!#fY:H!}B~!}B~!}B~!}B~!}B0!#NZ%ZQ1_!s/$!{9$!#NZ~!#NZ>X!#FS=X!#FS>X!#FS>X!#FS=Xf!#NZq2S4f>!#NX~!#NX~!#NX~!#NX~!#NXn!{'d!&~u=2!&~u>2!&~u>2!&~u=2!&~uZ!#NX_!$PvD!#n^Pv!#Mhn48!#bE5SO2S:0!#bHwS4f=!#Mi~!#Mi~!#Mi~!#Mi~!#Mi9!%z,4!%z5-!%q+&g01VbS:1Q5@Q5]O2S:!+~'%:!,jQ$!%sn1!sO&^O2S:!,j<%:3Q8|!sO;hO2S:4!sO&4!$;F'!sO5iO2S:!$~}$Q:5!sO>jO2S:!$pV$Q:!&q2&!sO7kO2S:7!sO&7!sx>lO2S:8!sO&8!$&b'!sO5qO2S:9!sO&9Q!+\}$!sO7wO2S::!sO&:Q25!sO;~O2S:;!sO&;Q6Z!sO:60O2S:<!sO&<!#D{'!sO48nO2S:=!sO&=!v=+!%|^3!s$'S:>eQ:>eg01WfQ!&0R$8qQ7qQ2!x&$?Q8t!s4%Q5]Q1}!%zy$!s=0^Q8|!s=6hQ1RO4S:@!s@4i!s@&A!s@4jQ1S!sq6k!sW&B!s@4lQ1DO4S:C!s@4qQ1j!sq6wQ25!s=6~Q6Z!s=560Q1?O4S:D!s@38n!tx%2iQ:?O1S:E!&2`4!%}q%:FO2S:GeQ:GQ4EQ1_eQ1_eg01XoQ5@Q:EO2S:HeQ:HQ1Kg01Z8S:I!&3:-tg01[@S:JQ37g01\FS:KQ5aQ5c!+mq%!+]c%:LO3S:MQ4~O4S:NO4S:OQ10Q!st2Q!so$Q:KQ!+]@$!s]%P!s]&QO4S:R!s]A_Q12Q2DO3S:S!s]&TO4S:U!s]AoQ5p!+\M2!+[G/:VO3S:W!sy&XO4S:Y!%~8$:ZO2S:[O2Q!-%,&Q2BQ1LQ6<!,rd$:\!'\u$:]O2S:^!$Gj$Q:\Q:LO!,''$!#A=Z@!t2'!tF&6!}<$!,t8&:\!#b|0!#Amd:^!#Am<!sB%!#Am9!sC%!#Am9!sC%!#Am8!sB%!#Am8fV!'/J$:_Q1~fY!s3&`Q1uf\!s3&aQ1kf_!s3&bQ!'m&J!s/$9_Q9KO3S:c!%j/H7Lf6Q9W!$`h,6n!%Z91:d!%Z9~2!+PI1yO2S:!%XH':f!#kId!ta]!+%u%!$_P$3!%ZE+:e!#46$gQ3?!%Y2'!uyf!%yD/!,Bw&O3S:h!t2330O8S:iO8!#n>o!v1L2}!#Zt%!#3%$jO3S:k!%\2,S:lO!%A#x!++4$9L!#4b+2Bf4Q74O2S:m!,|''b!$8D'S:n!#3O%!'3+%!s^&f6!u3$!#3s0S:o!#I5X!s+$!+Om=Q:\!%n\$fY!#I?/!%2O-]!#EK,O!#Eo,!#I?J!&[N~!&[N~!&[N~!&[N;g01]LS:p!#;6+qg01]mS:rQ!&Mw$1ZQ12O3S:sO1S:t!s<&6<!z2$CQ1ZQ:\O2Q7\!si,uO!,9<'S:vg01^FS:w!sF,xQ1[!#E6,u!#E'%u!sE$!%op':yg01^mS:z!s`,{Q15!t`&2S:|!sk$!s7$!sk%1!sk$2!sk/}g01_TS:~!sk+;0Q:s!u=&:\!uS$!sS&;1g01`:S;2!sS,3!sS-uQ6<!sS,4Q:\!s=&2hQ:p!$i^'OO2S;5Q!v`,O!v`%;6O1Q!'32&!sQ$!va&OQ1P!va$!si17!ve-;8Q:w!sE19Q3E!vd,;!#KW%;7!sE$!uw+;:Q:z!s_1;!vR$!tc$2!v`'O!sg&1!sg$!v`/;<Q:~!sg1=Q;6!uR'P!v_0>Q;2!sR1?!sR,;7!sA&!sV,@Q1P!sA%!vb'!-6<&;AQ!z''!s;$!z++2M!vI&!sP+B!vF/C!vF$!sB+D!z%0;B!vC&B!z%1;E!vC$!s\+FQ!yr/!s\%1!s\$!v80G!v8$!s\+H!yA,2M!v50I!v5$!sO+J!sO,;Bp,1D!sP,KQ2M!s>%!v/%!-:3';L!v-+Q2G!v,-I!}3%!sN+M!v+/NQ:w!sA,O!v'1M!v'&M!v'2PQ:z!s[,Q!v&1M!v&&M!v&2RQ:~!s[,S!v%-I!v%0TQ;2!sN,U!v$-MQ2G!sN,VQ2I!s='h!#so51Q2BfH!#HT+S;W!#F]<!sT%M!sT/!#ic>!sU%R!sU/!-$9?!sU$W!sU/Z!#G;<!sT%!#J^,S;!$9u'f!'Vm$_Q!-:a%!#Td%[eS;\O1S;]!x++fI!x'$fI!sK&S;^fVQ!sL%_!sL,Q!sL%Q!sL+`fe!sL&a!sL,`!sL%`!sL+b!$Jb;9OQ9QQ9RQ9SQ6YQ6]Q6^Q6_!#LH/!#L`-!#K|:!#Kv,!${K$!${N>!+sO76EQ3cO3!%b`1g01``S;!#F%$X!s7%aIS;d!+Mn&;eQ9_!s]+9K!+tE/7]O2!%}t$;f!#Sm&!%cB2;g!%+e>!s+$9xf8!#JY+!+t1&8!%,114Q9wO4!#K8,9W!s]/O4S;h!#K8B!#FJ:@!#G6N!#FlA32Q!#KO+;iO8O8S;j!#I]_6M!&#k0;k!#L'v:eQ32Q2z!#JS3t!sr\!#NZ$;O2S;l!%U1'yO7O8S;m!u:Z;i!thC9!+PuA;l!wk0!t]%n!#L_C!&~^[!+TR'!%01:<O6O7S;o!v0Yg01ag!wiVhQ7Q!x],O6S;p!{KI!#R>:6MO3O3S;qQ3?O3Q7Q!sJ'~!t>&2}O3S;rQ6wO3S;!,qN+!#QDd!%4bF3Q!&/I3!ufO!#Qs':LO2!%]F%!,sa-S;!%5-k!s+$e!s+$!%4v%!s+$gi2h4__p!sj%h!#8WD1YQ43!+z|'!#>i&uQ15f5f3O2S;vQ15f8!#FY,f9f:O2f;!#@8+wQ6}Q10f=Q15f;f:!#@T-xQ10Q44f>O2S;yQ:sg01bK!sD'z!#@a&BQ2Bf7!+X6%!sg$S;{!'m:$!#Bw&f6!tD%S;|!#@c&Q44!#><%8!sa&9!#=v$!+nC+8!#>U+!uZ1}!s5/!s+>!#TJC!s+$!%6s5!s+$hf!vQ$t!#B|%~!#>^%m!tn$fm!vu$fmQ1Oft!&2Z$!%76-fuf2fZfqfrfCfz!&2l/OCS<!#R;$!#U9$!#R;~!#R;,!s+$Fi2i3H!,of%ii2j3H2!,p,$ji2k3H39!z<$ki2l3H3!%<[$l!#TQBi2m3H3!%=>$mi2n3H3!,u|$n!s`Eo3H3!|8%oi2p3H3!|K%p!s`Eq3H3!|:%qi2r3H3!%>E$r!s`Es3H3!,es$si2t3H3!&D2$t!s`Eu2r!~G%ui2v2q!s2%vi2w3H!wW&wi2x3H!wX&xi2y3H!wY&y!w,'z3H2!$90$zi2{2r!#3G${i2|2q!s2%|i2}3H!#3`%}i2~3H2!tR%~i303H!,<A$3!s9%ii313H!,u;$31i322r!s?$32i332q!s2%!t>%=!s+$!,vs$@!s+$A!s+$Bi341r!sO$!,WN$Z!s+$C!s+$D!s+$E!s+$!&ew$GO!-^,+Q7=!}f'Q7<!}g,O2eg01bhS<1Q5@Q:MO2eQ37p-0g01cmS<2!#nq&NO3g01dJS<3!#o9+g01eNS<4!sK-S<5O4Q!su%<5O2n!#~8&20101eQ:OeQ1KQ:RQ:[!#n~25;!}{%<!#`n$S<7O2S<8!u-&<6!#n~d!#nN:@!tJ'Q8y!#o6+<6!#o62!#nvJ<8!#O?<!sB%!#O,9!sC%!#Ns9!sC%!#Na8!sB%!#nv+fPQ2aO1Q26fS!s0&;Q:_Q1~Q:`Q1uQ:aQ1kQ!#nb@6jQ:cQ6k!#nI7!#mrf!#m:~!#m:D:g!#?i2!#k]/!#j#~!#j#-:mO2Q!#ia'!#i={<6!#i=%U!#i=S!#:j$!#:|$!#i=~!#i=~!#i=~!#i=WQ:p!#5H+9!#^h+5;!#^h+<6!#^h$!sN+:!#^h,<;Q:w!sA,<!#^h/<!$0@%<:!#^h0<=Q:z!s[,>!#^h/!s[%1!s[$!#^h-<?Q:~!s[,@!#^@+<6!#^h-<AQ;2!sN,B!sN-:Q5;!sN,CQ<6!s=&2hQ;5Q;8Q;9Q;:Q;;Q;<Q;=Q;>Q;?Q!#eD1;AQ;CQ;DQ;EQ;FQ;GQ;HQ;IQ;JQ!#be1;LQ;NQ;OQ;PQ;QQ;RQ;SQ;TQ;UQ!#`6B!#_|>!#_j?!#_X?!#_F>!#_4+Q;]Q;^Q;_Q;`Q;aQ!#]m~!#]mV!#\8,!#[0D!#YhD!#Y;D!#WID!#V4D!#U'ZQ!#T;J;qQ7QQ!#SS6!#QF~!#QF$!s+$!#Q>E;uQ;vQ;wQ;xQ;yQ!#P#';{Q!#OU,!#Ns~!#Ns-Q!#Mr~!#Mr@!s+$i!s+$j!v[$k!s+$l!#9>G!+Ad$n!sRHo!s+$p!sRHq!s+$r!sRH!+~/$t!#:jGu!s+$v!s+$w!s+$x!s+$!#LU%!s+$z!s+${!s+$|!s+$}!s+$~p!#L,,!s2$!zs$3!zs$!#KrBp!#KmXJ!#Km+I!#Km/!#Jq%:P!#Kh'Q!#Kc+QO3Q!#K^-Q!#KY+QO3S<D!#KY+D!#KY5R!#KY$UQ:Z!'Yu/10!-fp%!'O;$2D!t]&S<EO!'YE%Q!&}w$<EQ!&oa+!$Ur~!$Ur6<!%P&=<!%P&><!%P&><!%P&=<!,$kh!&mQ,!&lrf!&lE~!&lE+!&kWm!,<P&6O!#cQ5!#KBy!&kR-!&k@%!|}%1!{F,!#8Qjf!,:UD7!&kHA!$X0~!$X0~!$X0~!$X0x8GQ8HO6!#72+8I!#72+T!y3,!#72,S!#726T!#72<TO3S<F!#72+F!#725U!#72$Y!$mP%!#8e%WO2S<G!t\%!'N8$:V!#73'H!#6w~!#6w?G!#6w=G!#6w>G!#6w>G!#6w=Gf!$xH~!$xH0!'J5,!$DLUpO2O3S<I!#G:,!$x7K9E!#aN'f1!sq%2!#3}3TQ!'Jh~!'Jh~!'Jh~!'Jh~!'JhF!|z|!%1~=<!%1~><!%1~><!%1~=<H!|z~!|z4H!#>rN!#{M+V!#{M5!|wOI!#6R$f1!#6O+!|w7!ya%!%%y~!%%y~!%%y~!%%y~!#<y+4!#<y'83!wp,!#<y,W!#<y6X!#<y<XO3S<J!#<y+J!#<y5Ye!$o],g01ek!'r|08q!st%O2S<KQ:NQ3LQ<KQ:Q!s/'T!s/'XQ2iQ<K!'eA+S<LO4S<MeQ<MQ58Q8q!s%$rQ2hO2S<NQ7qO2S<OQ<OQ8qQ!s7$p-0f0!sM+p-0f1g01g4S<P!-M=%8tQ4JQ7q!+Z}-f1O!-aE$1f!+oY$351si361k!xO$12c!xO%135136!s:&?!s:&2c12Y!y'$?S<QQ8t!tX%Q8t!tS%!$g_$O4!'wM+S<R!uk$O!sS7f!sS4S!sS=_Q1NO4Q3\O4S<T!sN=oQ5pO4Q5EO4S<U!sN@v!sN+V!sN@{!sN+W!tn@2!uC1!xT%OO1S<YO3S<ZO3S<[O3S<\O3S<]O3S<^O3S<_g01h9S<`!w~&2BQ2M!#xA%a!s4$AQ2I!$Ld$1!/]c'<bQ:]!-E@'7^!tI+1S<cp,4RDs!+sm&<!sq$d!%=h~!%=h?1!u,'!u5/e!#:_=e!#:_>e!#:_>e!#:_=e!#TTV!&`c2!+FhT!uj-fQ2{Q<f!#ve'!#:78!tx$!s1$!#9X~!#9X~!#9X~!#9X{S<g!#p_M:qQ:vQ:xQ:yQ:{Q:}Q;0Q;1Q;3Q!$[]1!#q1K!#rWL!|r6!#W_%fH!#3?%hQ2BfA!s3&i!#;v'<i!~l$!s1$!$:d$Af:fH!#3`-!s$%S<j!}W=!t<+!#4U&kQ2BfF!s3&l!t<,l!t<,k!t<&?fM!t<7m!~Q>!t=+R!t0&nQ2BfK!s3&o!t=,o!t=,n!t=&DfR!t=7p!#3K=!t=+W!t0&qQ2BfP!s3&r!t=,r!t=,q!t=&IfW!t=7s!#4E<!t<+!$y\%<tQ2BfU!s3&u!t<,u!t<,t!t<&Nf\!t<7v!#5?&fU!$U@$<w!#As'fPO2Q15fP!$U@&<xf]!sL&y!sL,!-7P$fX!sL+z!#v}r!%e39!#v}6!#q~>!s%/!$U{;YQ2hQ5HO2!$UL'6F!'9n29_!s/&!$V8$;eQ9TO3S<{Q!$U_+!$Ua&!t7BIO2S<|!$W?+!s<%EO2!s7'!/E:'a!tB33dO3!t?6!$Vz+<}!'ef@!s+%mQ2hf9O2!-K{/<!sD0<O2f<!$Vj-f2!sj6;!sL1!$WX4!sY5:!sY2!s2/3!$XO15Q!&]z&S<~!$X8{!/DTV4^O2S=0!$WE&=1O8O8S=2!#|%C!#Qe?!&_P$!/?H'=3!#j[C!-Mdw=0!$Xel!sr&!vS%tO2S=4!$UqA>O6O7O8S=5!uRZ=1!u$C!tH:?O6!uCB4Q32Q!xe+!tu%!/6zD!tSP@!tSC!-1~+:O1O2S=7Q32Q!%%0'O7S=!/KqZ!$'HIg01iDS=9Q2!&dL-!'_A'xO3O3Q<f!$X_76sO3Q=7!'^G,S=:!v`Z!#e>E!$_k+!$,i@l!vb4;!vb~Q!$\A2!v]-6JO3O3S=<!$\A:3nO3Q;lO3S==!$/i4!v`Q:f!zE;AO6!%0xE!uya3{!uU,;r!%2K$!uGLm!#4E_:k!#kL+3nQ:jO3S=>!yBH!s[%=>!{H%!sl+:k!s@'!{~%s!'Mr$<!#=C$!#37+!#8w$?!#zS-!$4]pi374__x9pB0137i385__x10!s5$8i39!s5$1!s5$9i3:!s5$2!s5$:!sg$!$5@/i3;4__p!tM$3;!#BQS1Y!&mj+<!$]H1=@Q15f8f5O2S=AQ!/N1$=!$`#->f?O2f@!$AO'=!0Ef$!&n6$10fBQ15f@f?O!$Ar+=CQ10fC!sd$!#Es&=D!$6~+2AQ2Bf:!$_D%;O2!#GG-Q!$`%'9!tF%!$Ay'=!%%~+f?O2S=FQ15f?!t0+GQ!$a11<!t0&@!sF%H!$a11:O2fAO2S=I!$8Z'10Q=FfHO2!sq+f>!sW,;!sW%!sT,!tY$@O!&qM,!-4b%=JQ2Bf=!s3&K!#J?'=K!u_1!sN$Q2Af>!&r<$!#JD0!$$Q4S=L!$$l=!s+A!$:]S37!s+$8!s+$9!s+$:!#j|$!s+$!$:u%!s>$;f0Q!$bf'f!ue%12f_!s0$f_!$bp$_Q1Offfmp,1jft!$bt1gfn!$bx%[fcfdfEflfDfs!$c&,OLS=!#V/$!$<0~!$<0>!$86$i!}K$!$<0~!$<0~!$<0~!$<0~!$<02:Q!#jb4!->c-O2S=NeQ!s&'58Q<OQ<QQ<SQ<^Q!#fF'<aQ<bQ<7!#e{'!#en+<dQ!#\\O<9Q<;Q<<Q<=Q<>Q<?Q<@Q<AQ<BQ!$Oc2!#\\~!#\\&!#[b>!#Zh?!#Yn?!#Xt>!#Wz+Q<wQ<xQ<yQ!#W:~!#W:q6j!#Vv><{!#UB&!-XY-!s/$<|!%,t&fQ9K!#Ui,O2Q!#Ua/!#SED!#QrD!#QEf!#O;D!#MfD!#LMD!#JpD!#IU~!#P9$<Q7QQ!#Hp6!#D&~pB01!$s{$!$tV$!$ti$!#C_6p!#CWX=@Q!#C2$=BQ=CQ=DQ=EQ!#A5-=HQ!#@c,!#>r~!#>r^Q!#=e~!#=e~!#=e~!#=e~!#=e~!#=evK!#=e0OeQ!s&'!#=e+TQ<]!#=e'!%Ja$EQ6<Q3\Q7^Q3\O1S=Pp,2RD!#|W%=P!$vJt!#|TVNO2S=!-CV==!-CV>=!-CV>=!-CV==Q!#|O~!#|O6!#|?$!0&;,!#|?9=Q!#|?~!#|?~!#|?~!#|?~!&D0~!&D0C0Q6!-}E%Q6<!#TG%!-\g$=!'g===!'g=>=!'g=>=!'g===!'g=c!s%$!-u,,!-\F~!-\F~!-\FX!-p-C!#e<$y!#d{$2{!-[|~!-[|B73!z4&7!0gb$!-[z~!-[zc1!#4sM1!#4sM1!#4sM1!#4sM1!#4s~!#4s<!#>|8!-Ai$O2S=SeQ!s&'!#>w+UQ<\!#>w,2F!1&@1!&#?'S=TQ7WQ5EQ7_p,2Rf!-0,&_O2S=U!#?2~!#?2I7]O2S=!&}4==!&}4>=!&}4>=!&}4==V!#?2~!#?2<!$<a$!uk%W!#?=CV!$<V~!$<V~!$<V~!$<V~212]S=X!#?@~!#?@A11!~-%7W!#k?'7W!%a+$!$dz&=TO2S=Y!#?W$Z!|H>Z!|H?Z!|H?!%-{=!sB%!#?WU!$Y[<!#}4W}Q2{Q!$c6'!#=[F<IQ=W!#vp-!$Z6'=TO2O3S=[!#=q'!#=e@Q!$yd$11f0Q2Bf0!-,c$=\!#p:+\!wy'f0!wv&]!#=A%!/d-%2FA!-$Wo!#<]~!#<]~!#<]~!#<]J!-2_%O2S=^eQ!s&'!#<]+VQ<[!#<]1=TQ86!#<F-=UQ!#3>~!#3>K86!zC+86!zC%!#31&_!#31=_!#31>_!#31>_!#31=_!#31~!#31Q!$oW2v!~Q%`!$'9N`!#3G'!#31]vO2S=a!#31+a!wl&!#3#~!#3#~!#3#~!#3#~!#3#N=!#3#'beQ!s&'!#3#+WQ<Z!#3#5>!#3#~!#3#[>!#3#+>!#3#0c!#3#=c!#3#>c!#3#>c!#3#=c!#3#~!#3#a{!#3#$d!#3#Nd!#3#f{O2S=e!#3#+e!#3#~!#3#~!#3#~!#3#~!#3#UE!#3#'feQ!s&'!#3#+XQ<Y!%?R/!$ok6f0O!,r?,!%?Y'!#m725;!$'w/2RD!$'u%!#3b~!#3b@7D!zj&5;!$82-!#dB%g!#3]=g!#3]>g!#3]>g!#3]=gf!#dBf!/Ab~!/Ab~!/Abc!/A5C!#dB$d!$EW+!#dB~!#dBAH!#S+&!$qt,!/AC~!/AC~!/AC~!/AC~!/ACy!%@2&!#6n5J!#|M0heQ!s&'8K!#6s$!,uM2g01igS=i!sq&!%%J$<OQ<RQ<_O3S=jO3S=keQ=kQ2^Q2k!${b$=lQ=j!/R]$=lg01jmQ4Rg01l4S=mQ5[Q38Q3LQ37Q4~!s/,2iQ37!%%v$S=nQ3LQ78Q8rO1g01mMS=o!/TM'1S=p!sF-Q!s42oQ5mO1!s93r!s95x!s95|!s9461O1Q2i!s9'!,j&2S=qg01nRQ4DQ8uQ:Fg01!0P'$5<O2Q<LO5S=rO7S=sQ!vM%tdQ=tg020>p,2fxQ4RQ!v4%=nQ=q!sk%Q<Lp,1RQ5<Q5=Q5>Q5?Q4DQ4H!,{N$Tg021IQ5`Q4UO1S=uQ3LQ8rQ5D!#;&$!s4,!$~~&!s9-\!s40]!s40^!s40_!s40`!s40b!s4/5E!s4,o!s/'_!s/%g022RQ6!0Jx$RO1!$k1$8rQ8i!s/&6!sb+m!sy-L!t/0M!s40N!s4'g023ZQ16Q1<O1S=vg024bS=wQ=wQ8lQ8jO2Q8iO2!tC+5x!tL'o!sv-R!t+,r!s=-T!s=+8j!s/'!tq+|!tP+5jS=xg0272S=yQ=xQ=yQ8kQ8jO3Q8iO3!sx-Y!u=0Z!s40!x#05\!z4%!z1$3!s$aS=zQ2ig027^S={O1Q3ZQ8n!t<%!&vn26Q3SO1!&vs716Q3R!sB-!&vg'!&vV73V!sO,!&vE&!&v486Q3U!tA8w!sB$QO1S=!&x>6~!sE$T!t`/!&v56!tW-!s=+3[!s=9!#DQ%!sB8\!s=9]!s=9^!s=9_!s=9`!s=9b!s=85E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9!zu95!zY&!&~R<!s$c!t@$JQ:M!s/'P!s/'S!s/'WQ2iQ:J!#4\+Q2i!%A5%:JO2!#4|$:J!#5:%qQ<OQ8rO2S=}Q8t!s4%Q<XQ6!~+&!s=0WQ5|!s=6VQ5x!s=6UQ5r!s=6TQ5m!s=6S!0^0+!sB4R!sB-2iQ=}!#7239S=~Q8N!%=;&^Q8qg028dS>0Q2k!-6h$2S>1Q8tQ!s9,Q!s[$O4S>2!#A\$>1g029m!#>I+38!#>L%=rQ!-7X&8Q>2O3dQ39Q2^Q4JQ4HO2f6f5f4f3f2Q7XQ=lQ=j!s+$!#C9+f0O3i3<1lpB013<f1Q=sf0O6ON!0jj-g02:nS>3Q5@g02<3Q=~O1S>4f0!-/R$!0p#&Q4xf0g02=7g02>?Q8ug02?GO2Q>4O2O2Q4~O3S>5Q5!%M;,34!t0%@J!%GD,=~O4S>6!0l3<!#@z&O5S>7!0z807;!tv%AN!tv$O2O1S>8g02BPS>9!-0\$Mg02CW!sF%3S>:!0le%!$dX$S>;i3=1R!v2$=S><O2!v+&><!0my;!0ma-Q54!tm+!0mb/S>=O2S>>f0!st$;Q10Q!vu$Q>4f1!vk+>!0od'W!1'5$Q5!1&]'!vQ+Q!v=2!u}-1Q>8Q!uK0Q!tB$!t9+3!t986!t9V4!t95!t#57!t#V5!t#2!u8%!t#29!t#V8!t#3!sT@9!sT0!ve&!sT<<!sT1!sL:=Q!1%>/S>?!-]J'!sX=!-9<&=uO2O1Q!{/+Q2iQ={O1O3!tDB>!tD1!vO%ef0O1Q>?Q4IQ4LQ7X!#3A$!s+$!}19f0!sk+!t%+@!t%3012\f1Q4Ff0O6!|5;?!s\1Q55Q56!tQ'V!tQ3!s_-B!tR-!t<-54!t<?A!}K1g02DZ!};$=fBQ1K!t:<!~&2!-Bm,fBQ!1,b$\O3S>@!sA3`O2Q4bO3S>A!sA3dO2Q4eO3S>B!sA3gO2Q4hO3S>C!sA3jO2Q4kO3S>D!sA3!1'?1S>E!sH3!1'#3S>F!sJ3qO2Q4sO3S>G!sA3!1%I1S>HQ4wQ!1#C-D!}A62ZS>IO2S>JO2S>KO2S>LO2S>MO2S>NO2S>OO2S>PO2S>QO2f0Q1KQ>@Q>Qg02E4S>R!tP,AQ4OQ4Y!0~F%!s2$O2dO3S>SQ4weS>TO2S>U!#8O-ERS>VQ=zQ>TO2!|D$4Gg02FVS>WQ=yQ!s+$!%v]/O3S>XQ13O3S>YO1S>Zf>Q>TO1!#<C%>ZO2O6!uk&>UQ>ZO3!zp&>ZQ4J!s@%f0!y&$!zW%g02G\S>[Q2h!uC$GQ4GQ>YQ4[!-hc&!1b8%Q4GO2S>\!#iL%1!/X_+!tw%f0!tg$Q4[!t%&a!-tO&[!sP+f0!sE/!t-&[O2!sh%Q1P!si$g02H9S>]!s6%!#i\~!#i\>49!#i<<!sB%!#i<9!sC%!#i<9!sC%!#i<8!sB%!#uso!#g897!/q-+7}!#f5BQ!&/P'4!/0n%3CQ!'jx$!/B%0124f0Q1Pp+01!0q^~!0q^~!0q^~!0q^}!s+$!+nf~!+nf@1!|9=!sB%!|9:!sC%!|9:!sC%!|99!sB%!|9Q!$n/8!,Nkq!+~hE!1a+C!,]%q!%CS:0Q9gO7O8S>^!$rum!,N8<!,\o$3>f8!%2b-5f3!,N%%9qO2!/Nm/9q!%5{'>_!#r3d!s+$!,N99!&XU,!,]-%+01Gp!+|k3!$ll$!%u~~!%u~~!%u~~!%u~}O6Q>XQ>]!#AA/!'pw~!'pw?T!#5B<!sB%!#5B9!sC%!#5B9!sC%!#5B8!sB%!$$k^!#>^1!,Blf!,NFO!/[3&!#3cR!#3H08Q3CQ43Q6T!#Eg%!'pt%!s/$:0!#~<E!#3%7f!,B|:!'pg2!zr%!#@_~!#@_~!#@_~!#@_~!#@_~!#@_<3!#@_=3!#@_>3!#@_>3!#@_=3!#@_j!'a42!%g>7!2&`%!'a<:!#A@g!,h^C!,h?D9n!#46M!#@U~!#@U-oQ9pQ9rQ43Q!#?}~!,g87!#?}~!#?}~!#?}~!#?}~!#?}@O8Q4WfCQ4ZO2f0O6i3>1QpB213>Q1KQ>AQ>PQ!#[k4_!#[k,_!#[k%`!#[k$aO2S>b!#d|+!#[f%a!#[f-IGQ=vQ4!sQ$cO1S>df>Q>aO!#[K'd!#[K-bQ>d!#[K+d!#[K/b!#[K&Q!#[F2cQ4aQ!#[2'4aQ!#Z`-a!#Z`'!#7E~!#7E=!#\d$4a!tY$S>!&0G=>!&0G>>!&0G>>!&0G=>e!#Bp_!$rs2!%sG$nf1Q3kO4!$r{H!%`A$!s+%2}!%e8$6sO3S>fQ7QQ>!&0aB!x/$!#5_/!to,!%\f+A!0LT$f2O2S>gQ>gO3!#5%4f0!,KM,!,A3$!+QT~!+QT~!+QT~!+QT~12]Q>cg02JOQ4a!$[z~!$[zCQ;d!$4e$>hQ4aO2Q15Q4aQ=|!#zX$!1'k=>!1'k>>!1'k>>!1'k=>i!#B7|!-<u5Q!&$X66p!0ZQ%!-<`3!%~}&3l!'|G0O!,]yf!s_:!$PB+!1IgF!'Rp]!&Q$&Q3vO!,]>~n!%wI$!,]>/!,Oh/!v$E!va;!u\B32!1'e+!#_VB!srAyQ2hQ>!ya${!#7d,!s[@>f!+XQ+!|n$!$SYr!s+$!-/q=>!-/q'Q!-/d-4f5O2f!+?W$f3!+=b&6RQ45!sK&>!#9U&6f7O!2?N$>j!#32$>j!#32%!#H$C!#H-`1D!#:T2!#H-~!#H-,!$dd~!$dd~!$dd~!$dd62!#H-,`!#H-$p!#H%+BQ>O!#H%5c!#H%,c!#H%%k!#H%$lO2S>m!#H%3l!#H%&ef>Q>lO!#Gl&4eO2S>n!#Go+mQ4e!#Go'4e!#Go/e!#Go+n!u%&d!u%4CQ>N!u%6f!u%-f!u%&o!u%%pO2S>q!u%4p!u%'hf>Q>p!u%,hO2S>r!u%,qQ4h!u%,h!u%0h!u%,r!u%&g!u%4DQ>M!u%6i!u%-i!u%&s!u%%tO2S>u!u%4t!u%'kf>Q>t!u%,kO2S>v!u%,uQ4k!u%,k!u%0k!u%,v!u%&j!u%4EQ>L!u%6l!u%-l!u%&w!u%%xO2S>y!u%4x!#N2'!$-6%f>Q>x!u0,!$-M'2S>z!u7,y!23$/!u>&!s8'!uE0!sM,!uL'z!uL&m!uL4FQ>K!uL6n!uL-n!uL&{!uL%|O2S>}!uL4|!uL-!$0:%f>Q>|!uN0!$0S&2S>~!uP,}!$0o0!uR-!s:&!uT3!sQ+!uV'~!uV&o!uV4GQ>J!uV6p!uV-p!uV%?0!uV$?1O2S?2!uV3?1!uV'sf>Q?1!uM,sO2S?3!uD+?!$2i$!u;'s!u20s!u%+?3!u%&q!u%4HQ>I!u%6u!u%-u!u%&4!u%%5O2S?6!u%45!z#/S4!wW$?5!z#1S4!wU$?7!u7,6!$4_-!z#/S4!z#6!sM%!uL'7!uL&v!uL04wQ50f<f1g02K[f1Q!27EM!27<=qQ!27/4Q4}Q39f0O5O2i3?2HqpB013!#9~$ZO!+XW7i3@3Hms!t{$!%dh$G!s2/i3A4__rc!s:$A!su$@i3B4Hinv!s4$B!#:w&11!#:w40!sh$C3Hfr!sS$C!sSED2H!$Gi$D!sRC!s+$[!#<F'!sL-12b000i3E1e!u-$Ei3F5Hacc!u]%Fi3G4Hac!uK%Gi3H4Hsok!s4$Hi3I3Hfb!s3$Ii3J3Hv!s3%Ji3K5Hpin!sk%Ki3L4Hsc0!s4$Li3M3Hs!sx%MQ4V!xo'2GQ4H!s3/!28zFGg02LfO1!$Aj40!sC%NA!sC-!$?F10Q>S!$?F%!s>3!$?C&!s>3k!$?@%!s>3o!$?=%!s>3s!$?:%!s>3wO!2CP>>{O!2C5@?0!$?1%!s>34!$?-0!$PH0!{w'!#3/$y!#3/,y!2=I$!sF%>s!s/'!|c'>k!s/'!|~'?!ss'>{!s8'4!s8'w!s/'SQ4{!}/3!s$$!$Q_$!$Q\/!2@c6!$O<&O2ei3N3Hh1!yK$Ni3O2H!s2%Oi3P2H!yp%Pi3Q1H!s1$Qo").
Qed.
End AtB2.
End FXG.
