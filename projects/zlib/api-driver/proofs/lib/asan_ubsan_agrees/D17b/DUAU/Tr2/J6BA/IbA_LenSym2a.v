




(* ZIB_A, arm group LEN (g-residue,           ): LEN's slow path on the dsl ASan image, the symbol at here when it is
   not a link (the ASan twin of                  's ls_term), in the footprint form: from here (ls_B; a0 = the
   entry) op = 0 or op >= 16 goes to the common tail: &length's shadow checked, hold >>= here.bits,
   bits -= here.bits, length = here.val; to the op dispatch ls_E. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6BP Require Import IbA_LenSp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbA_LenSym2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_DistPre. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenFast2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Cl1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Cl2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenSym1a.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_IbA_LenSym2a () := KReplay.lz_vm "#$TQI47Corelib4Init5Logic2or00!s@9eq!s@/7Numbers7BinNums1Z00C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<InflateState7code_opK!tJ?1C56Stdlib6ZArith6BinInt1Z2le!s`@2!sD=8positive!sKI3C9!uvZ3J6S7InflMem?!ue$bits_range!wS83and!w6{9!tO+!vr>t!ubh>!t9$val!ua%!uFy8!t3'!u%h=!zL&!u$&!wc78eq_ind_r!v^<6modulo!sF<3powK!};;1!u>h:!u>'eqC<!svZ4D17b4DUAU3Tr24J6BA8IbA_Cl2a:cl!xG$top!u]=div!tKx8cl!{#$6!vc29Datatypes4list02I4!ti&9micromega:ZM!s1';!t~%!td$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB1I!sFA!vF76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!wX8!t|35!sJF4K!uHL!tA77EnvRing5PExpr!zvF3Op203K!usA1!smI5!t_E!zK=6option02!wn<8B!up&!sH6!{c-CZ!sT$Checker_sou!xK?bool00K!sFA1!t@A=!t@0C!{;<4find!#?_F1!#6Cn<IbA_LenSym2a;ls!#?q$!#7m>4land!#7nw;cl_srl_here!yCE7!#Cn=N02!#;}[2E1:SymEx2Expr4zaluK4ELinuxProcessSemantics5Riscv5Instr5aluop!td/!#CG2!#F3<7div_po!#B`<Bdiv_lt_upper_bound!#<U<mul!v\E5!sf=add!#49E3!t2E3!#Af76!#Af$!#Ad<shiftr!x-_6MemRel4cell!zhj3D6A6Segs6a8s6a_seg!wu=?!u9%_!xE%w2!#M^=N00I45stdpp9bitvector;definitions2bv00C!sI@;bv_unsigned!sPA5bv_eqK!t?D1!{+84True!#Eg]!|h12zw!t{A4BvWf!#QS9x00C!}K@7Prelude5bvmapI!u%[4LibA5ExecF7mstepsF00C8!#L#ZPropExec4mkst!zXu7s6a_rom!to\7CatExec6wbytes!w%;?!s<26BvBase=Z_to_le_!sc%!vDeget!#Ml<3sub!zI_9!zI%Tac6reg_in!#=}A!#HC,5Lists7ListDef6Forall02I!#4a^!t\%8sidecond00C!stgc_denot!vFi3mkEC!vC;3app!wUjNoVals!ssi2F0!usjF0'K!xOo1!#?<F;branch_!sX$5K!#@bie!#H;$!sto;!stp3!stp!#`]=1Z03!wNT!vXq6!ylp5!stp3!stf6region!{VV2!#aX[!#;h$J6BP!#LN-p<ls_opm1_term!#NH59SatDivModCZ_mod_nonneg!s,&!sWCdiv!sW2!#:Y:>pow_pos!sN&I!#BK<0!sj<:pow!sf&!#H|E6!#TRH!#Cbked!#I6e<cell_read_at!#JN<of_n!sF>9mod_small!x/6;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!#h+8!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#Y,;3nat!#s]3!#Zj4!#Gne3rdn!#[zC1!#FERbytes_le_to_Z!#Htm9ShadowSym<sh_apart_sub!t0x6sh0_rd!#F2B1!#E<e9scs!#E=n=!tj%_o!}@%!szh7pins_ok!#`y<prod00I!#=pn!#ao=!t<$!#6lkv!vDj8vb_go!#HJk8f!sup7rg!su$I!#?zl!#M{f7flat_ok!#M0<snd!t6f6sok!t5@fs!#;K<7add_0_r!#5aJ>Riscv!sE+8store_ok!x8i>symex_!s{'!#A62Peano2l!#A454Znat5Nat2Z6inj_le!#:HA7!#=j%!#>|<to_na!#4hi8!z`&!{W]!#\^,6acc_in!sqg<rng_acc_litZ!#hT@mod!#?n73no!yt==mod_pos!#hhA!sM$neg!sM25!#?j$PreOmega1Z;div_0_r_ext!sL>mod!sL'!#7};:comparis!~K$!up<!sL%e!#GKC!#}5%4!#ir=3Pol!#uiE!sp&5!sOK7!#I[E7!#Jg75False!#5A`7!{I%F7accs!~eb!sr'8run_accs!#sRn;IbA_DistPre5lsE_C!~8i4RV!$2p]!sq0;entry_state!#7s;6length!w-g<symexF!#{1$!#T~e9sym!u4%!#XWq:!stp<!stp4!stp@!#@Qfs!y^$00K!srm1I!y5p!#B<f3run!#C'freg!#4gb!vK+_reg!#FRjchang!#X|`!st-sr_pins!u\f5sr_i!#F5ginv!w?i4s_pc!snf9mem!#Qfd!vF+_log!#{u72ex01!$Cy;tra!woh6sr_ge!uA`!#4N,6szwrapC3!#}/$7tactics<f_equal_help!$+#D4!uNcAux>!tX%32!#`J%!$4bx1a4ls_B!#?iz4ls_EC>!u1x2a3FXG3AtB6lt_mem".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac prune_rel_ug := ltac2:(Ltac2.Control.enter (fun _ => Ltac2.Std.clear
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.LiaTuning.rv4_ids Ltac2.Init.false (Ltac2.Control.hyps ())))).
Local Ltac rlia := prune_rel_ug; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.LiaTuning.zify_noeuclid_nosat; Z.euclidean_division_equations_cleanup; xlia zchecker.
Local Ltac lia ::= first [ rlia | (Zify.zify; xlia zchecker) ].

(** b2, both image, NEW (image-free): the UBSan check of the shift by here.bits: bits 6 and 7 of the bits byte *)
Lemma ls_bits_top : forall t, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t < 64 -> Z.land (t / 2 ^ 8) 192 = 0.
Proof.
  intros t H. pose proof (code_bits_range t) as Rb. rewrite code_bits_eq in H, Rb. change 256 with (2 ^ 8) in H, Rb.
  apply Z.bits_inj'. intros k Hk. rewrite Z.land_spec, Z.bits_0.
  destruct (Z_lt_le_dec k 6) as [L|G6].
  - change 192 with (3 * 2 ^ 6). rewrite Z.mul_pow2_bits_low by lia. apply andb_false_r.
  - destruct (Z_lt_le_dec k 8) as [L8|G8].
    + rewrite <- (Z.mod_pow2_bits_low (t / 2 ^ 8) 8 k) by lia.
      set (x := (t / 2 ^ 8) mod 2 ^ 8) in *.
      destruct (Z.eq_dec x 0) as [E|NZ]; [rewrite E, Z.bits_0; reflexivity|].
      assert (L2 : Z.log2 x < k).
      { apply (Z.lt_le_trans _ 6); [| lia]. apply Z.log2_lt_pow2; [lia | change (2 ^ 6) with 64; lia]. }
      rewrite (Z.bits_above_log2 x k); [reflexivity | lia | exact L2].
    + rewrite (Z.bits_above_log2 192 k ltac:(lia) ltac:(change (Z.log2 192) with 7; lia)). apply andb_false_r.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac lia_hd :=
  first [ lia
        | match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd ?P |- _ => let A := fresh in assert (A : P) by exact H; lia end
        | match goal with H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd ?P1, H2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd ?P2 |- _ =>
            let A := fresh in let B := fresh in assert (A : P1) by exact H1; assert (B : P2) by exact H2; lia end ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia_hd ]
  end.
Local Ltac sh_sep1 :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450880 + 1 <= _ \/ _ =>
      replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia; sh_sep
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.



Section AtB.
  (* b2, both image: t = the entry at here *)
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S t hold bits FN : Z).
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H10 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw t.
  Hypothesis H22 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (t / 2 ^ 8).
  Hypothesis H25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hold.
  Hypothesis H21 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits.
  Hypothesis H23 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Ht : 0 <= t < 2 ^ 32.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t <= bits < 64.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 504 <= S.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA FN.
  Hypothesis HFN : 504 <= FN.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis ZS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M S 7176.
  Hypothesis C176 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 176) 8 (Z.shiftr (S + 108) 3).
  Hypothesis C408 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 408) 8 (S + 108).
  Hypothesis W272 : forall x : word, FA + 272 <= bv_unsigned x < FA + 280 -> M x <> None.
  Hypothesis W92 : forall x : word, S + 108 <= bv_unsigned x < S + 112 -> M x <> None.
  Hypothesis Rf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 504.
  Hypothesis Rs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis Rsh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.

  (* b2, both image: two stores: &length's shadow address to frame 272, then length = here.val *)
  Definition lt_mem : word -> option BvBase.byte :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 272)) (Z_to_le_bytes 8 ((S + 108) / 2 ^ 3 + 2147450880)))
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 108)) (Z_to_le_bytes 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val t)).

  (** op = 0 or op >= 16: drop here.bits, length = here.val; a1 = op, a0 = val, a2 = &length *)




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
Local Ltac obF_sc :=
  unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac obF_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac obF_vb :=
  cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac obF_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac obF_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac obF_acc :=
  unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn; try symexF_acc.

Local Ltac obF_sc_A := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac obF_sc_B := symex_cbn; symex_auto.
Local Ltac obF_acc_A := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac obF_acc_B := cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac obF_vb_A := cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end.
Local Ltac obF_vb_B := try exact I; symex_auto.
Local Ltac obF_fb_A := cbn [fb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end.
Local Ltac obF_fb_B := try exact I; try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac obF_sok_A := cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end.
Local Ltac obF_sok_B := try exact I; unfold rg_goal; cbn [fst snd]; symex_cbn; repeat match goal with | |- context [Z.to_nat ?e] => let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n end; try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac obF_pins_A := cbn [pins_ok]; repeat match goal with | |- context [reg_of_nat (Z.to_nat ?z)] => let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in change (reg_of_nat (Z.to_nat z)) with n end; symex_cbn; repeat match goal with |- _ /\ _ => split end.
Local Ltac obF_pins_B := try exact I; symex_auto.
  Lemma ls_term : (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op t = 0 \/ 16 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op t) ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenSym1a.ls_B) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistPre.ls_E) lt_mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (hold / 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bits - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val t) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op t) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 108)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 13; 21; 25]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using All.
    ltac2:(KReplay.run1z (kr_t_IbA_LenSym2a ()) [] "#,:-p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000S10g000JS11g000dS12g001BS13p,1tO1g002`S14O3g003>S15g003ZS16g0048S17Q!s%'g004]S18O1O1S19O1S1:O1S1;O1S1<Q!sx'O2O2g005B!t/+6WS1=Q15Q14g0072S1>!sQ'S1?g008RS1@Q!s<'Q16Q!tE-Q!t/%AO1S1B!tJ%CO1S1DO2S1E!t:$8n!s`'!t5,:BS1F!t5'Q1@Q!s4'!t,4!s%/CO1!s$1S1G!uI+;a!t52!uj-!t0$!s4&Q!tj%HO2S1Ig00=4S1JQ!w@$=RS1Kp,1t!sJ&LQ12Q11!s+$!s>$g00>2S1M!tt'!w4&N!s6$!w5$OO2S1PO2S1Qf0O3i201zpB0120g00>OS1R!st$LO2Q!xS->i!tx&6!t='Q!u4,3g00@9p,1tp,2HtO!ta&g00AYS1S!t~%MQ1NQ1<O2S1TO2S1U!vp+!sf$B6!sf+!v>+!sE$2S1VQ1@!sk/6Q!x=%WO2S1XO2S1YO2S1Z!s_$VQ1YQ!x}3BO1S1[O2S1\f0!sJ%p,2Hh!t9-4holdO2S1]!t<$!s5$!t?'!s`$^O2S1_O2S1`!s]$]Q1_Q!sv%!s1%2!uj%CTS1ag00D4S1bg00D`S1cg00ELS1d!sI%F5S1e!s1&^S1fQ1fg00G=S1g!wv%hO2S1iQ!sV$Q!sQ$Q1fQ!sD$!s6+gO2S1jO3S1k!v`$G\S1l!z#$HHS1mQ1bO1O3S1ng00HhS1o!s8$g00IHS1p!si$p!tR%IfS1qQ12f2O2S1rf2g00JDS1sQ12O1O4f1Q!s2+S!yz$JbS1u!s8$g00K@S1vg00KdS1w!s;'LOS1xg00LnS1yQ1yg00MNS1zg00MnS1{Q!sQ&Q1xQ!sG$Q!sB$NRS1|!sB:O6S1}!u$%OaS1~!u9$8O2S!zy$PDS21Q!s<&9O2S22O4g00PkS23O7Q!s}9Q!sx$Q22g00QKS24g00R2S25!sm$[O2S26O4Q23O7O7g00RUS27Q1yO1!swB0Q24Q!sb+S28O8g00S7!sZ,zO2S29g00SYf0f2Q1Rg00TKS2:g00TkS2;O2S2<Q11Q!s9$UKf0f2O2Q2;O3dg00V7!ts$4f1O3O4S2=i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!~\$4i254__x2!s4$!uu%2!|,%f0f!#4P$f1!v1&>O2Q2>pB1000pB1124!s+$5f0p,4bits!}4+p,2HbO3i267__arith!tJ$6i272H!t:%7i282H!tT%8f1f0O2n20010!s#$12!s/&i291a!sc$9i2:2H0!sW$:i2;1H!s1$;!sb=!s]%S2?O!#6++Q!#4G&PO2S2@!#3b,7g00VVS2A!#6=&2BO1S2CO2S2DO2S2E!uU+!}/$W;!so$!t+,g00X`Q2@!#8y5!sq%FO1S2GO1S2H!#8u%2IO2Q!#<5%Y>!#4,%!#5h,!#52-`!#4q1!#4=-`!#4=/!~c%Q!~Y&Q!~C%1O2S2JQ!}v&Q1v!{,9!{DDg00Z_S2K!s7$!yG%NO2S2Lg00[BS2M!#6u$2NO3S2O!{o+PQ!|O+!tHW!t7%4O2S2QQ21Q20!t$+R!t$,!#3e7Q2RQ2PO7S2SO8O8Q29Q2=!|:%!|-%!{}%!{u%!t5$@f0Q1^O2S2T!#8u$!v[%U!#9,'f2O2S2VQ1@f2!sP$O2!{|+!|&+!{|$holdf1f2O3!{g%!{a%!{[C!zw%!{P%!{KIQ2?O4!zE+[`g00\lS2W!#:p&2@O3S2X!{d$!#;&/!#B2+2YO2S2Z!zJ$]XS2[!#@<%2@O2S2\Q1@Q!|>/!{/%]O2S2!vI$_g00^3S2`!|m&!{$6V!{$>V!{$?!zvE!xt-2R!xSCS2a!t4$!x9$0O2S2bQ2U!x&/S2cf0p,1tf7O2!x$~129S2d!vI6@Q14!#4R%e!vT=!sB%!vT%!~S3!#=P$!vV,!|m@QQ24Q!~2&LQ2M!#Dc$2fO3S2g!|x&!vr;!tT$!vB~!vB$hO4g00^TS2i!yv&Q2^Q2h!vY7p!#G7$_@S2j!sO%O2S2kO2S2l!vj>l!z@a!#>VF!w#/AO1O3!#4s'mQ!#?FLg00_]S2n!s7$g!s|02GO1O3S2o!t%+!#5GLXO2S2p!#>-$2k!#5$,!#4z%1tf6O2S2q!xZ~129O5O4Q1=Q2\Q2_O2S2rQ!#49'1Sg00`@S2sp,1S!#<V+2A!s%$BO1S2t!#NB'2uO2S2v!#4a,!#=q+wO2S2xO2S2yO2S2zQ1@Q2y!sQ1!t%-!s]'{O1S2|O1S2}O1S2~O1S30O2S31O2S32Q2`Q2vQ2x!zU6!#6J$vO2S33!zD=!sB%]Q1_p-0!zGZ{!z^V!~_%!#<C'34g00`]S35!s[7f3O6S36O7S37!zvJQQ21g00aAS38!{/'5!s/$uO2S39O3S3:!tL+;!ztCi2<4__p!#Dl$<!vI'=!#66$f!wX$<f!wZ$!#Sz&2sf1!t;&>O2S3?!#FE3<f0!#3C$S!xu0!s%+!#S^+3@O1S3AO1S3BO1S3CO1S3DO2S3EO2p,1Sp,2HSO3S3F!#5n~29S3G!#92:!{C$3H!z$>H!#92z!|>+O3S3I!#94B3H!#94~!vD%JO4Q2i!}Q%Q31Q3J!vU82vQ2j!sI%O2S3KO2S3L!v`>L!}b{36!#9ER3C!#9E-3MO7S3N!}RI3:!ss$n!s2$I!x81~!x3%O!#9EK!}G2f1!#9S$3EO2S3PO2S3QQ1@Q3>Q3K!#9Y0!}:-!#[J$S!|Z2R!y<~!#9n-zQ32O2S3Sg00adS3T!#Gz$b!y6%wO!#[6%b`S3Ug00chS3Vp,1MQ2sp,2FA!#Oe2!#3/$W!#:5'3XO2S3YQ1f!s%4hO1S3ZO1S3[O1S3\O1S3]O1S3^O1S3_f0O5!uC$0p,4C176Q2yg00eC!th%!#9k;wO2S3!#PM=3`!~im1!#7~&wO2!~YD`!~Y~!~Y$O3O6Q3UQ!wh&3YQ3_Q2yO5g00elS3ag00fJS3bf0O1Q3bf1O!#e~$!s3$2O1!t/$3!#Mo'fmS3cf3f2O2Q!s/$1O2O3S3d!{0%!#Vd%3cf2f1!sI%2f0O2!sh%3bf3O1!sA$3!sV%S3eQ3d!sB&4O1!t$$!sB&g00gWf2!tO%f0!uZ0!s-%0i2=2b!#YD$=i2>2b!#;V$>i2?1n!s1$?S3fQ3aQ!uW13e!|{$=!s+$>!s+$?S3gf0Q2Ng00h;S3hQ2N!{/0!#;G$!#;P'!#;_-!s;/17Q!#;d$iO1S3jO1!s$AS3kg00h^S3lO3S3mg00i:S3nQ3kO1S3oQ!#he$3k!#Z`'3cQ2NQ3mO!s1+oO2O3dO4!x`$;S3p!vn%Q2NO1S3qQ!uB%3kQ3lg00jDS3r!s7%O2dO3Q3oO3S3sQ3TQ3qQ3mQ3qg00jgS3tg00kAQ2M!uI&uQ3qO2S3vQ3vQ1=g00kmS3w!ys$3RNGg00m;S3xp,2fxp,1Rf1p,1Mg00nBS3yO5Q!sB&f0Q3n!#F<3!vg4!#\//AQ!vlGzO1S3{g00o\S3|Q3|!{]%n!#4J:2A!#OP$3}!sl/~O2S40O1S41g010dS42!|F$sQ2y!#on?!s%7!y@5!s%9{O1S43!tO$44O1!s$QS45!s,%6O2S47!}K$48!uo$vO1S49Q42Q3[!#n:+!sG$:Q3y!#8E&11!xg$11aS4;f0Q3hQ3u!#D1&FO1S4<O1S4=Q!zh$4>O2!t+$ZO1S4?O3!si+Q!sd13jO1S4@!s\&A!s\$g012hS4B!#dc2O2S4CO1S4D!sv>iO1S4E!sv&F!tT%!uL+1S4G!sb>AO1S4H!sb&I!sb&3!sb,J!sb=!uy%K!sb&LO2Q49O3Q3bQ3uO1S4M!#h~&13ES4Nf0Q1aQ4MQ4F!s/'I!s/'L!s/&!t&,tO1S4O!t&$!sK'A!s/'>Q1mQ4MO1S4PO3!s$-2g014RS4QO3S4R!u',!#6x$4;!}7%O2S4SO3S4T!#6T$i2@1qpB112@O2!s$'S4UO2i2A2R'pB012AO2i2B1b!s3$BQ3fQ!#5s%!#3R&z!u~&VQ3{!#4Q&z!#4Q14V!#4Q+{!#4Q04W!t}&!su-Q!#4D%z!#4D%{O3S4X!#4D%4V!sT$tQ!#4&&Q!#3},Q!#3x,Q3m!~P%yO5S4Y!#3w+f1Q!{U,4UO2!u_'!uZ%g0152S4Zg015SS4[g016aS4\!#<#%g017mp,1Rg019!#n=$aQ12!#3Y%!s1%1t!s0%Q2@!s9'!#bG%!s3&!{R%!sI%y!s/'vQ1mQ12O1!xJ03S4]g019TS4^O3g01:aS4_g01;jS4`O4S4aO3S4bg01=4S4cQ2;g01>Bg01?4S4d!yl$|O1S4eO1S4fg01@BS4gQ1[g01APS4hQ4gQ1Og01B^S4i!#Bk6!s%[3_O1S4!~V$kO1S4lO1S4mO1S4nO1S4oO1S4pO1S4qO1S4rO1S4sO1S4!{l$!|[$vO1S4wO1S4xO1S4yO1S4zO1S4{O1S4!uN$}O1S4~O1S50O1S51O1S52O1S53O1S54O2S55Q4dg01ClS56!#NO&2O2S57O4S58!|o$[Q!v['DJg01E<Q!v&%!sm%9O1S5:Q4dQ2IO1O2S5;Q4dQ14O1O4S5<!si%g01FJS5=Q4iQ!tR%>Q3XQ3_Q!vv/!ss%?O1S5@O1S5AO1S5BO4S5C!sm+GXg01HfS5DQ5BQ46!#6}%!#8&%5EO3S5FQ5DQ!t0%!#pu5t!#8c/5GO3S5HO2S5!#4+$[Q5=!t%'!#|F$!uF/J!v1,4Qg01J2!sD'!sL/K!sp->!#AY24<!tM/L!u{,!uf%MO1S5NO4S5OQ1mQ4[O1O3S5PO3S5QO3S5RO3S5SO3S5TO3S5UQ1J!||$!$+Q'2Q1@Q4eQ1KQ2sf0Q!xI'!#nE+!$'Y$1Jd!s\+!#J65I!#J'<!sB%!#d6]!#q;;!#R1F!#rF$D!#JZ'O7S5V!#Q~'5V!#cUG=Q2b!#c[%DO2O!s8%U!#zh%D!#qd/124f0!vH+fE!#l\~2129g01LAS5W!#i;%O2!wM$5!#l\'5X!s4'QO2S5Y!#s]-g01M2S5Z!#r2'YO2!wp$!#OL$YO2S5!#qk'Z!#tA0Q5Z!tA05XQ2\!t'3cS5\Q1N!#P?$5]!#nD&NO2S5^Q3`Q3H!sY/S5_!t{'!sI$`g01NKS5ag01NgS5b!sr%!#L]$!#Kv$C2Ha!vG$CS5cQ5`Q5a!u#'xO2S5d!w_-CS5eQ!t_%30O2S5fQ5^!sT&30!$5R%4Q31!u`1S5g!t#&!tO%30!tO,!tI'h!tI0!sh0!sF$i!tF&1OO2S5j!tF,1OO2Q2e!t>1k!t>01O!t>5l!sH'X!t61m!w]%S!ut$!t1%!#XG$S5nQ5d!#il'!sJ+S5o!xF3!tw%WO2S5p!tw-W!v?+1X!v?3q!u#1W!u#5r!v?0!sh0!sF$s!w_'DO2S5t!w_-D!w_,E!tF3u!w_1D!tF5v!w_1E!tF3w!uf'!#eq'|!#6i$xO1S5yO2S5z!t[,5y!u{,MQ1N!s7$S5{!tf3|!tf05y!tf5}!tf0!sh0!sF$~Q5Z!#b=$O2Q33Q5dQ2z!wn7<O2S60!wn-<!tq,TO2S61!ti062!wq1<!ti463!wq1!sk$4!tl065!tL'[O2S66!tL-[!tL,^!v4267!tI1[!tI58!tI1^!v4269!tF&2]O2S6:!tF,2]!tF+2!tF4;!tF02]!tF5<!#3@0!tF4=!tF'CO2S6>!tF-C!tF,DO2S6?!tI1@!tI1C!tI5A!tI1!sk$B!tL1C!w4'!#O=+6D!tR$?!tJ'YO2S6E!tJ1F!w51!sc&!tP5G!sN'[!tE1HQ5WQ2@!tb$Q2\Q6B!ts'E!#8Y9T!#8Y$64!x/'U!sO1!#iLr2RQ36O7S6I!$2&Ag01OK!#tsU0g01OoS6JQ2Q!#bZ&!$2uF<O2!$2r/O7S6K!tr+6K!$2UD!s+$!#t6,2bf!xf$LQ1!#aK%f1Q14O3!w1$<f1!#?}$!sB'2!sB/2!$2m8!s+$<f0Q1H!#@>+Xf[!#Pd%6i2D8__sat409!s8$Di2E!s8&1!#?d$Ei2F!s8'!u;%Fi2G!s8'!uG%Gi2H!s8'!$3z$Hi2I!s8'!t:%Ii2J!s8'5!s8$Ji2K!s8'6!s8$Ki2L!s8'7!s8$Li2M!s8'8!s8$Mi2N!s8'!u&%Ni2O!s8&2!u&%Oi2P!s8'!u&%Pi2Q!s8'!u&%Qi2R!s8'!u&%Ri2S!s8'!u&%Si2T!s8'!u&%Ti2U!s8'!u&%Ui2V!s8'!u&%Vi2W!s8'!u&%Wi2X!s8'!u&%Xi2Y!s8&3!u&%Yi2Z!s8'!u&%Zi2[!s8'!u&%[i2\!s8'!u&%\i2]!s8'!u&%]i2^!s8'!u&%^i2_!s8'!u&%_i2`!s8'!u&%`O3Q1Qf9O6Q1@g01PVS6MQ4aQ4fO2Q!s1%57O2O2eQ!#U8'!s;$8O4eQ4ZQ4[Q4bQ5<Q5Tf!$Nw&!s^&;!si+!#M%&2S6NO3!sq3<!sq1CQ5Sg01Q`S6O!#kS2Q2yf2!#LW%2y!|O$!t@$2yf0O!|n%0!#L15!sJ&Q2yO3S6P!#L?<!sB%!#L?F!#KfA6J!#3%+!#KLE!~8$0!u:%!#K-%2yO!sT%!#J~>1!#J~M!sR4Q1K!$-F+2j!#X1$S0S6Q!#W>$6RO2S6SO2S6TO2g01SPS6UQ2yQ6Tg01T3S6VQ!#u\$!$/8$6TO2S6W!#M[%!$/N0!t-$!#GK$6XO2S6YO2S6ZO2S6[g01T^S6\Q2zQ6W!s+$Zg01UGS6]Q2z!sq$Rp-0Q2zO2O3g01UmS6^!vX$!#=:$2f0i2a1x!uo$a!s9%Q12g01VRS6_Q1@!v'%O1i2b1y!sM$!#`A$aS6`!y1%!#`'%2yO2Q6TQ6Yg01W0S6a!t6'!s%/M!tB$!t='!s19M!sS'R!tY%WVS6b!tg+X9S6cQ1M!tg&4O2i2c1m!sc$c!s+$?Q1N!s%$!$X}$NO2Q6SQ6XQ!ta82j!taE!sJ$!ta+Q!t\'Q6cQ2j!tW,!tR1O!s%$!tR%!x,$dQ6R!yC%X]S6eg01YBS6f!tY,6QQ6Q!tQ:6f!tK'Qf0O1!t;&aS6gQ3_Q1OQ6dO<S6hOBOBS6iO<O6!~/56[!}y>[!#W:~!#W:A3!$KK'6jO!$4^+2S!#W2Q31O2S6k!#W51^O2S6l!#F@/!#30$f>O2!#32~29O4O3O6O8Q3tQ1oQ3bQ2fO1O1S6mQ6m!#lx$g01YaS6nQ6mO1S6og01ZCS6p!#7k'nQ2s!#8k&>O2S6qQ3!~j$rO1S6sQ3_O4g01[IQ6mf0O2S6t!#|>+1[kS6uf0O1!si'BO2S6vO3O2i2d2bs!u@$d!#:I4C!#9V0IQ5Rg01\h!$=n0!#vI42}!uX%w!#`2%6x!#`='6yp,2FAp,2FNQ2vQ3Y!#v4'5GO2S6zp,3AmS!s+$F!#:05=Q15!#TX$vO2S6{Q!$2q%!$?S$6yO2S6|O2O2S6}!{R>}!{RK!$=>V0Q21Q!$;p+6~!$2:F!$<a1!u@$70O3S71!#GX'!{qH15f0!#c>$2uO2S72O2S73Q1@Q72!s>%!t&%4!#G%%!$Dh&S!#;}~2129S75!$/d6!xl%3YO2S76!wy=!sB%!#?He21!w233XO2O3S77!wx'7!#3{F!w,+!}A$79O2S7:!vn,2FA!voF!#cn_!$3R76z!|`'!|s$!{q$7;!vv>;!vv0!$]05!$h^$r!$h8/7<!$N%`!#Oz$!#3I,!$#u+S7=O2S7>Q!$gY+!$C[%2S7?!#DI'!$;|G!xV15G!xV%@!xr07?!$<#P!$eV'5Q7=!$eT$5!$F8$5GO2S7A!s3$!#Pp1!$e]/2FN!wg&3HFN!$\d~2129O<Q10!tr%Q6vQ5EO2S7BQ6r!u0'Q6q!u1&C!sJ&46O2S7D!#L,6I!#8b0JQ5Qg01^J!sJ&!#7+%Q2vp,2ZS!z`55n!zI=!sB%!$C2_!$LZ,!$\QD!s+$<S7E!t=&3=!$\P1!#Ue$S7FQ!$JC~!~%:@Q14!#7Q%G!}u>Gf!$J@m7!#N9B!t>$!v%~!v%95Q6|!$ls-Q17Q!$45%7H!~w%IO2S7J!vF>J!yre!$HzI71Q21!$Hq/!ts$!$HlW3Q!#3d'6yO2Q7I!#3[5<Q!$HF~2129Q75O:Q3tQ!#F4,Q6oQ!#Ez/7DO1S7K!#~4&O4Q!#E]+Q!#EX&NO3!#L%%!#EG5J!#3c0KQ5P!#MW&4O!#WY&6NQ!#X[6K!sb1!#~:'Q!#X[+!#E@'LO2S7LQ3_Q2vQ2vp,4C408!#Xm&v!t?$!#XI$v!#XmEvQ2vO3S7M!z<>M!#@Kf3:Q6J!#E/+!#XmIQ72Q72!#Xo+!#CqI!yFa1KQ2vQ6TO2Q6U!s1%Q!#XC$33!#I%%6TO2S7N!#Ni$!s<,YO2S7OO2S7PQ6\Q33Q7N!s+$OQ6]Q33!sQ$Rp-0Q33O2O3Q!#Wv2!tp$aQ1@Q6!$`w$v!#WG&vO2S7Q!#WJ$Q!#S%:7!#]|=7P!#S%w34Q3MO7S7!$u|C3;!$U}G!#SS&!$h$I=Q3<Q3PO2S7S!s4$?Q!$UU$!$v41!yU+p,2HSO2S7T!y]D!#SCk!#4$>!#@R%LO2O1S7UQ3_!#4'8!#30$NO2S7V!#46>OO4eg01_fS7W!#3W$O2O6!s$/g01`GS7X!s\-!$3x%8Q5UO3O4S7YeQ7Yg01aT!#4C%!sH&O!s/'!$4T'!$5'&!$5X+!$6n%Q!$7f&Q58!$4;+!$<s/7Zf0O4Q!tY07ZO4S7[eQ7[Q2[!$@V%!$BL$!$GZ/19O1S7\O1S7]Q3lO3O2S7^Q3n!#L,%!$EA0!se$4FO2S7_!sJ$!%&D$S7`!sL4!$FM+WO1S7a!t'+b!wu$@!s^%c!t+5>O2S7d!t+$!%7[$!sO$e!sO5AO2S7f!sO%bits!sO%g!tX>BO1S7h!tX+iQ3nQ46!s^%jQ5aO2S7kO2S7lO2S7mO2S7nO2p,2H9Q2[Q7`Q7np,3H10!s5$cQ7mp,3H22!s5$eQ7l!s5$5!s5$gQ7k!s5$1!s5$jQ5a!s5$3Q3lO4!s$,!t~,!w>$Q6q!w<1!w0$!zw'4O2!sD2b!sD-:!sD4d!sD,4iQ5?O1S7o!sL4f!sL1@O1S7p!sL4i!sL-d!vV$S7q!sL&5a!$Hs&!#P|$reQ7reg01bhQ4a!wM$1ag01d6S7s!#]&$dVS7tO2S7ug01edS7vQ12Q7tQ7]Q5>O4Q1aQ7uQ!s=+4EQ54!s=57!un$!sT5=Q7o!s=6@Q7p!sk6hQ7qO4Q1mQ7u!|n1S7wO3S7xeQ7x!|X$!%?9'2F!z@$yQ1@!#?;%{O2S7z!#:m$!#9G$2r!s2$!|,%!%?s+!zm$2S7{!%?s$!$HA$[O2S7|O2S7}Q1=Q3S!s[&!#;_'!$oU+HO1S7~O2S80O2S81O2S82!{#%83O2S84O2S85O2S86O2S87O!za%yQ7z!#;65y!#;6=y!#;6'7EQ7Ff0!si%!#Qq%AO3S88!#?0~!#J+67z!u#>zf!$l\~!$l\O5x!#Ik,S89O7S8:!#=w'89!$klY!y~$8;O2S8<!#iU$!$5@1!$kk3!zi$!w|2=!w|~129O4!|<$ZQ87!s/$!x#$!%/j7Y!x;=!sB%!#BL\!%'6,2m!#A?F!%&7&!$<914Q!%&,~!vM,2rQ86!s/$\Q2_!vJ52\!vJ=2\!{_d!$2P,!#Y1K8>!t=&6L!#Y188?f0Q2_Q2@fB!#^#~!#3182_!vP>_!#31~!#31Eo!~y+@!#cV,8@!~vZ2^!$4]$@f1!$<\2!~p,2\!wP~!wP,!~]&`Q85!s/$!w+$!~Z5]!~Z>]!~Z+2aQ!%=?$!%BF$2!#wXE!#\nr!y]>1_!#4Sa!%GZ+2P!#4SGTQ6l!#NQ2!%EY%!v9~!v9$!xF%7}Q8!s/%{Q7|!#=75{!#=7={!}+-!{&'2Q1n!#c<+t!},Z!#ceC1Q2!${4'!%5J94O6S8A!#mu-!tQn!$@N0!tQ;5O6O!#i;0!#nTH!~u%i2e4__p!#R8$e!w&1=Q2Uf2O2S8B!wW$5!$kM$S8Cf4O2Q2V!$@^95!#3E$!s+$ef0Q7|Q1!%S,+!#F@%fJp,2HbO6!}S~!}S87|!z+>|!#82}28!wn/8!#7]Y1[O2!%Yh8<f0Q15!w-3O!$kl&!w5%!#7o~!#7o'3SQ83Q2[!%0E$!#<U5!#H`=2!#H`'Q8>Q8?f0Q32Q2yfA!#>M~!#>M832!tv=!sB%!yAz6jO7S8D!$Kt+j!yDU6kO2S8E!#=w$!$^L1!#=w,z!vz~!vz,!y-%82Q5a!y7$3Q81Q!%@6681!w9=!sB%]!#qI~!#qI&!#dF%!%;<-!#qI_@Q3>Q80!#qB~!#qB;O4!#\21!#\4%!%u6'1fDS8FQ4aQ52O2S8G!$YF$8GQ5{!#DR$!sT,Q!sO&3O2S8H!sO&HQ1X!sO;9O2S8I!sO&I!#EL'!sO5?O2S8J!sO&J!#gq%!sO7@O2S8K!sO&K!#5g&!sO6AO2S8L!sO&L!{j$!sO9MO2S8M!sO&M!wn$O2!#]<1O2S8NeQ8Neg01gN!#f?%7sQ6fQ1!sD$OQ7v!s4%Q52Q5{!#\#$!s=03Q1X!s=69Q2^!s=6?Q1!s=7@Q1[O4S8P!s@4AQ31!sW6!uH$4Q1mQ8OO1S8Q!#g818RO2S8SeQ8SQ3lQ5aeQ5aeg01h]Q4aQ8QO2S8TeQ8TQ2[g01ilS8U!#gd-vg01k:S8VQ2:Q5HQ4QO4S8WO4S8XQ1=Q!sT2Q!sO&F!sO&YO4S8Z!sO>DQ5NQ14Q16!#hP$8[O3S8\!se&]O4S8^!seA>Q3~!$?$2!%55/8_O3S8`Q2;O4S8aO4S8b!sy=8\!sO&cO4S8d!#_2%eO2S8fO2S8g!#_$$!y{%3YO2S8hQ!$6&$1^O2S8i!#5P5h!#5P=h!#5Pd!%TCNQ!$:9'!#5@P!%S^/3!~r$!#5G5!#a9~!#a988i!vz>i!vzd!#`5,!$'o@@Q21!#vl,!vzO8<Q15Q7A!$kX2!vs+!#`0~!#`0$!#65'!$7q&7C!#7M%eg01lFS8jQ4aQ5HO2eQ2:p-0g01mQS8k!|E'WO3g01mnS8l!|e,g01o8S8m!sK-S8nO4Q!su%8nO2n!tc'20101eQ8XeQ2[Q8ZQ8g!|w,47O2S8oQ!$9[$2yQ5EO!%%y$S8p!y'6o!y'>of!#^]m!}#F!$>x146O2S8qO3S8r!yDW6L!}@/46!}@9!#H&'C!#D-E!#}/_!wD6p!wD>p!}IeD!#CoI!$C81EO2O3!}\^EQ!$B{'!z;'!#HF=!w>~!w>%!}l/7D!}l&B!}l'!|p&5F!}g+Q!}b,YO3Q!}]/Q!}X,YO3S8s!}X,s!}X6Z!}X%^Q8f!$5>0!$Y2$!}Y%vQ8[O2S8t!}\&uO2S8v!uQ$0!#JF&u!#JF8u!yU>u!#JF~!#JF0!yU$3:!yU&!uD%wO3S8x!y[0S8y!$<uWQ3>!s{$!v>&z!#J]~!#J]9S8{O4!wt&14O2S8|g01oU!%M[$8}O6!yy,2sQ7V!sL&~O!$Ie&7V!u:,O2S90!z7'8\!z77]!z7=]O3S91!z7+91!z76^!z7%bQ8!s/$!tj+40O2S9!tb&!#|q$8_O2S93!tg+!|;'3~!sA&5Q!%L/%206S96!tb+1!$2P$2;O3S97O!#X1594!z^=!sB%]Q!$7|t89!#bi-!#c}[!$WU2~O2S98O3S99!{6'9:!#6VO!vm%!vM$<!#6\0!$9$M8;!#N}%!#E:,!ti$=O2S9>!#6x'!t;%?!$9D9!#zu+2!#6z~29Q2[Q95Q97!y465!y4>5!y4,!y12!$MwO98Q21Q9;O!$MwA95!$Mw~2129g0216S9@!|M+0Q3!#r=59!#_T=92!#Lon9:!#LER9>!#L6~!#L6K!#6N$40!$r>$9!#J'$S9B!vW>B!#LL~!#LL/!~Q%99!$_S&!tq$CO3S9D!#Leb2sQ9=!%BF$!#Lm~!#Lm=Q6Vg022KS9E!%P4'3_!#;%$1!%N,$!uh&FQ6^!#Yp%9EQ6QQ15g022eS9G!s`+!sX+!$Pz$!%Nm&S9H!$vZ,!|06F!xW>F!#3=h!$dX+!ta&IQ21Q9C!#3MCF!%}H~2129S9JO4Q3q!#8Q%40!%_/$f0O2S9!#aF%9K!|/&6RO2S9LO2O2p,4W272f1g023GS9M!sg3!u]$NO2S9O!sj$NQ9LO2S9P!#9e$!s<,A!#>e$QQ6\Q9OQ9P!sB,!}M&!$Ou,OO1S9!tT$SO2Q6_Q9OO1!$PK@9NQ9!%#+&!t_%TQ9LQ9S!%#/9s!%#/Es!sV'!%#/4s!w8%!%#/2S9UQ40!uE$!sZ$40O2Q6RQ9RQ6hOBO<O6f0O4Q9Q!#4O5!vx14O2S9V!wa&VQ93O2O!#84=!sd29O2S9!%Ky%9W!sd-!#Aq'!#4}4!$m>E!#AMU99Q21Q!$l{'S9X!#[/A?Q24Q9D!#@s'!#BsB!swJ<!#AlK!s+$!$mP'=!#AR%0!#Ag%Y!&T3+2sQ9Y!#4i%ZO!#j?&5Q9=f!$2=%2Q9?O!$mr9!wp&=O2S9[p,2FAf;!#R2~2129i2f3Hx!s3%fO2i2g2H!%2n$g!{[%O8!#oJ2!$T_%!us%\O!$nF,8_!#K_'!~J$!#Ih%Q!#Ic+3nQ9\O1S9]g023nS9^Q4BQ8_!st$O1!#I}%!#SV%!#K}/`O4!#LL4a!#LL<aO3S9_!#LL+_!#LL5b!#LL$dQ5a!#S]28v!uf,8[O2S9`!uC6f0O1Q!u:&[Q14O2O1S9a!u=-!vc$0!#MR%33Q8uO2S9b!v=$!sx549Q3[!#Lz'c!#Lz7b!#:U=b!#Lz`!$]YG8y!#K,H!$\|'8z!$Bo1!$\g~!#JJ'`Q9c!v\6!&0r=9!&0ro8w!#={C!&0j~!v#%!#JE+2vQ3[Q3GQ8{Q6VQ!#BW-[!#BW0!{T%d!#BW4Q!#BR59HQ3[!{b$RQ!#ZQ&9e!#BM7d!w@>d!#NdiI!w@Jd!#B=~!#B=$f!#B=-2vQ!#B302vQ6QQ3[O1S9gO2S9h!#B;$3W92f1Q!#B5'2v!#@J%i!#Am&hO2S9j!#6_%!s<'8t!#B'$kQ6\Q9iQ9j!sB,!#\[%!#@T+8!tD$lO2S9m!#B'%i!#B'H9TQ9hQ9m!#Ax_9U!$lF%7QQ9gQ9lQ6eQ!%A>Kg!z-&9eO<!#Au-k!#Au:2vQ!#Ak,!&QM+6wO1S9nO2S9o!#B#F2vQ!#Au-o!#Au~!#Au?3:!#Au1p!#@|F8x!#AuL!swH!#]&19nO2!$1H+!#B0V72!#A~/7!#3T&q!#A~,3>!#A~+2sf1!tE%!#B,:9[p,1S!#Az~!#Az$!s+$f!#>&%!#Am08|Q!#fS&90Q!#>383nQ8~O1S9rQ!#>y/!#A82\!#A86c!#A8<cO3S9!#mo+9!#mo6de!$4=/g024N!ss-!$0c$!sv$O2S9tQ8WQ1aQ9tQ8Y!s/']!s/'a!s/'cQ1mQ9t!$ec-S9uO4S9veQ9vQ4ZQ7s!s%$tQ12O2S9wQ6fO2S9xQ9xQ7sQ!s7$p-0f0!sM+p-0f1g025]S9y!&0e%7vQ3qQ6f!%GJ-f1O!&CW$1f!%P,%h1si2i1k!x/$12b!#7T$12h12i!s:&9!s:'b12?!x/$9S9zQ7v!tX%Q7v!tS%!&%M$O4Q3_O4S9{!uh$x!sN:~!sN+|!sN=BQ46O4!%&T+S9}!s{?5L!s{+~!sN=NQ14O4Q3[O4S:0!wT$xO1S:1O3S:2O3S:3O3S:4O3S:5g026hS:6!vr%!#l:$7=!%\&%6Rp,2R!%Q3'RO2S:7Q9!&TK6=Q76!#J%%3!#Lr$!#m1'7=O2S:8O2O2S:9!#6h<!sB%!#F>F!#4h878!#_;F77Q9C!#z6$!%>E+>O3S::!#5z,!#jdE7:!uf&79!uf'f0!uc&;O!%H-/!%D>H!#z<`:Q!|#5!%P,%O2S:<eQ!s&'4ZQ9xQ9zQ9|Q:4Q!xj440!xj/!x_=!%I5&40!#Dq$9AQ!xT'=!xT>=!xTa!#HK@0Q21Q!#pi'!#D^ADQ21Q!xeS15f0Q9Y!ui&ZQ!xZ~!xZP9]!xZ+>eQ!s&'!xZ,}Q:3!xZ+Q2sQ5oQ46O2Q16Q6!~~$?Q47!#IY'6Q!#4D'1S:@p,3Rsh!~g&:@!#QQ6!#f<-!#cy':A!xx>A!#Inn9!&cOC:A!#qT~!#qT%89S:B!&+}'g028ZS:CQ!%8}%xQ14O3S:DO1S:E!s<%!sS%s!&c`%5oO!'>2%!&,g%:FO!&Vq,293S:G!&-Q+3H!#AR%14Q:F!#Ew$:F!sB$!#AM&g029ZS:H!&/-,@!tX&2S:I!sf$!s7$!sf%5Q:F!#Wr$!sf,:AS:J!sf,:D!uF&5o!uF$!sN,gS:K!sN6:Fp,1S!sO'!s]$2!t5$2Q:BQ!&']&!v/'!s7$!v-'2y!v-$!sK'S:L!v,,Q:G!sc+!v#0!$K/%:L!v#0Q:H!t:,!un/L!un&L!un0Q:J!sU,!u@'2y!uh-Q:K!sH5:LQ2v!sH+!%p~$:L!ua%!&80+!y%+1P!y%&MO1!x~+t!uv&1PQ2@O2Q1Q!uk0!sm,2eQ1=Q5!%JP$Q!s:$!ud-!&9G,@!t7&!#4q$!s4%Q!um%1Q!um3!tu-M!un'@!un1!sI61Qp,1t!up,!%me$Q!up'!&;Y,!{v,Y!us&N!us,!sN&!xn%YQ2Z!{v&!sf,S:O!v,2!t&-6E!xv-O!xv&O!sB$!v80!&=8-@!tW&!v;'2Y!sa&5Q:O!v;5!u@/N!u@'Z!v>3!sL7:O!%51&!vD+Z!s>%!y6/T!y60T!vA&P!y67TQ1U!#36&!s`%S:!yB7TO2Q6!'Kg,:Q!v8&Q!sB$!yJ4T!yJ&T!yJ0T!s^&5!s^$!yJ7!u1$P!u1'U!yJ7!sI0:!yJ11U!s;%!v+%f?!&0:$!yE,D!v&&R!v&'f@!y@'DQ1Sf!&0k$!v/$!s2+!v&-!s:&Q6?!v$,1KfA!&3,$:S!v2&S!s`&!v2+!sH&!y1$D!y?0DQ1KfB!sf&T!v:&T!v:3!sH&Q:R!v8'SfC!sy&!v?/!s;'!sN,KfD!s9$fD!vB,S!s:&!sG&E!s3'!#XQ;sfV!$FC$:UQ2sfO!s3&VO!#l&&:VQ:@O2!s1$UQ:?!vU$!#XaDsf[!sq&WQ2sfT!s3&X!s~,X!s~,W!s~0]Q1_f?Q1Rg02;MS:Yg02<3S:ZQ!&7[%!wl$eO!zq,f:O2S:[Q1@f:!sH&fGQ1RQ:YQ!s]%!{/%Q61!s]0B!w~$fB!sE&fV!sZ1P!sZ$2e!sZ0!|'%f!#6N&f^!sZ0!#9I$Q3HeS:\!s]/!#3R$fY!sH&ffQ!sF1a!sF%a!sh'5]Q5_Q5cQ5eQ5fQ5gQ5hQ!&FY'7~O2!&;_+!s4$!%[]$!$cA/000!&:5/7~!&:/2!&;V/!$c}1CQ5pQ5qQ5rQ5sQ5jQ5kQ5lQ5mQ5zQ5|Q5}Q5~Q5tQ5uQ5vQ5wQ66Q67Q68Q69Q60Q62Q63Q65Q6>Q6@Q6AQ6CQ6:Q6;Q6<Q6=Q6DQ6FQ6GQ6H!$u#$!$/a&!s%8aQ1bQ1c!'R~/3]O2!s71\O2S:]!s:1[!sK'g02<TS:^!s1%==Q12!&T2+S:_Q1iO3g02=!sH&>G!sl$OO2Q1jO3S:`!#W[&Q1lO!tb;^!tb+!t8$Q:_Q:]O3!sK1ZO2S:a!s:'iQ!t%4!#Fs$!s7%!#Fw&!'To+!s+'!#G1$f3!s6'qQ12f7O2f8!%kZ+O4f!s\2!sL$6!sL1f8!sD08!sj3!'Uh$!tP5!sT$5!sr24!s~1!sl,!#c|Cv!#O>U!'-B$L!#IY'!$}yA!#qWD!%mt$3@!&Wo'S:b!$U{L4!%n\+3i!yp%c!sn+d!$~5$!tqB!u0V:c!u|$Q!u|4{!sr[!u|&WO2S:e!s}'!%$k9:O6!#fX$!uOX:d!#ySC!tE9;O!%6QA:eQ24Q!wF+!trH{!yMa17Q7\!xe%f!#ViG:fQ24Q!'6&'!{$F!s=8g02?0!u1U3IQ!&HA-O6S:g!$Z1O2Q39O3Q6J!s7'!'3R&7?O3Q:f!$w3/!wA~12Q3}O2S:h!w<Ih!w<hQ!vLK22!vA620O3Q:h!vAe:b!|1;<!%3=/!w$W8r!#d>+7?Q8qO3S:i!w'H!s[%:iQ9I!#e+-8r!#ry%:?!#ry1!s$1!#s/Fi2j4__x!s:%ji2k4__x!sB%ki2l4__x!%5Y$li2m4__x!#[#$mi2n4__x!#[/$ni2o4__x8!s4$o!s+$<!s+$ei2p4__p!t-%p!#@6D!#Bt&f4!#Bs&f8O2S:j!#Bu/1@f7!#JK,f8f9O2f:!#J6+jQ1=f<Q1@f:f9!#JO,!#D_'8!#D_$8!#D_&:Dg02?!&{o%S:k!#M,&sf7Q2u!#H7$2jQ2xf6!t8%!#JS+!sy'9!sy%9!sy+!sk&f9!sc,7O2f;!sc1:[fAO!$:[,8!#Ib%lQ2sf9!s3&mO!#Io'm!#a9+!s6$l!#It'!vA/!s+J!#w{'!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!%:N%!s+$pf0Q1E!uu&f!tq$ff!w^$ffQ2Yftf{!%6f,1Sfuf|f2fjfkfJfzfIp+01Bp+01UOC!#at&212D!s+$E!s+$!%~^$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$!$at$S!s+$!$5;$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$:i2q2H!&Q;$qi2r3H!&V-%ri2s3H!u+&si2t3H!&RR%ti2u3H3!{w%ui2v3H3!|:%v!$>6Dw3H3!|u%wi2x3H3!}8%x!s`Ey2r!&SD$yi2z2q!s2%zi2{3H!&S]%{i2|3H!&S|%|i2}3H!&TC%}!u/'~3H!&Tz%~i302r!sR$30i312q!s2%1i323H!#}5$32i333H!&Ux$33i343H27!s3$!t@%si353H2!s3$35i362r!t?$36i372q!s2%7i383H!&XE$38i393H!&Xd$39i3:3H!&Y'$3:i3;3H!&YJ$3;i3<3H!&Yi$3<i3=2r!wC$3=i3>2q!s2%>i3?3H!&ZH$3?i3@3H!&Zg$3@i3A3H!&[-$3A!ty$ri3B3H!&[e$3Bi3C2r!t`%Ci3D2q!s2%Di3E2H!t^%Ei3F2H!t]%Fi3G2H!t\%!zn%qi3H2H!t<%Hi3I1r!s1$!{#%@i3J2H!tL%!{3%!&Wh$!$Yc$:!s+$;!#nL7!%~I-O2S:neQ!s&'!#nQ+~Q:2!#t,4!%}3$!#t,L7L!#3~'7L!#O0$!#t5&!$yL=:o!#t5~!&>h65LO2O3S:p!#<ENp!#zK'!#tVW!'#i$LO2S:q!#7D+q!vD&!#th~!#thM!%w[%O2S:reQ!s&'!y=+:0Q:1!$H//!$+06!'F}$[!$SG'0!yo-!&9M&Q3[Q9gp,2Rs!$U0&gO2Q9f!yv86{Q15Q8tQ!&J2%:s!yd>s!yda!&I]B!$tq$!&IDR73Q15Q9qQ!&H~~!&H~8O:!$4k'!#zI5r!wp&S:teQ!s&'7W!x_%!%|]-g02@1S:u!sh&!$3Z$9xQ9{Q:5O3S:vO3S:weQ:w!x@$o!$-i%xQ:vO2Q11Q:xg02A=Q3Vg02BJS:yQ50Q2;Q1aQ2:!s/64QQ1mQ2:!$4-&S:zQ1aQ6nQ7tO1g02ChS:{Q5BO1!s>-Q:{!&eG'!s>35NO1Q1m!s9'!t#,|g02E3Q3kQ7wQ8Rg02FEQ12Q4]O2Q9uO5S:}O7S:~Q!u^$;0dQ;0g02Fep,2fxQ3VQ!uE%:zQ:|!sk%Q9u!%{k$]Q4^Q4_Q4`Q3kQ3o!$8{$yg02H6Q4dQ3zO1S;!tz$7tQ4i!$Hh%!s4+!#~;&!s9-h!s4/3Z!s40[!s40\!s40]!s40^!s40_!s4+5>!s/%g02IEQ5!&|i$S;2!sE'5!s/'N!se'gQ2CQ5:O2S;3!sy,4o!t//4p!s40q!s40r!s40s!s40t!s40u!s4'g02JSQ1Wg02KaQ7pQ;3O2O!ts+:!s/&7q!sc-y!sc-LoQ2WQ7oQ5:O!u'/{!t=0|!s40}!s40~!s4/50!s40!wv$m!y}%3!s$aS;4Q1ag02N=S;5g02OIS;6!%CD%3[Q;2!%Eu$;5Q;6!%Bt%3_Q4hQ5BQ7qO!sE$mQ;5!tY%S;7Q1fQ5M!t~%!%H011!'Q&Q!s%xG!%Dr+!%Dx%;8!s739O1S;:!sO3!s$3S;;!s;7<!s,%=O1!%Jn86Q!t%$!%Js616Q!t[$!%Jx7!v[4!t1$!tG->!s^+!%K0716Q!tj$!%K5616Q!uC$!sB41gQ!s~-!s=,!$2^%!sB8h!s=83Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=84j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=850!s=9!zp&!%SW2!s$c!t6$VQ5H!s/'F!s/&8\!s/'`!s8-mQ8V!#6-&?!sh,!$M\$8VO2S;@Q!%Qq$!ss%5HO!#6e$@O1O3Q;?!sU&9xQ7tO2S;AQ7v!s4%Q9~Q5N!uq%!s=0}!'Ll+!sB4{Q5B!t0&A!#9J'9S;BQ7Z!#Bs%1RQ7sg02PUS;CQ1o!&?O$2S;DQ7vQ!s9,Q!s[$O4S;E!#By$;Dg02Qd!#@U+2;!#@X%:}Q!&@?&8Q;EO3dQ2<Q1RQ3qQ3oO2f6f5f4f3!'#}$:xQ:v!s+$!#DV+f0O3i3K1lpB013Kf1Q:~f0O6ON!'Y\-g02RkS;FQ4ag02T6Q;BO1S;G!'m%$=Q!'^4&Q4Nf0g02U@g02VNQ7wg02W\O2Q;GO2O2Q4QO3S;HQ!'\t&pB113I!t0%Xe!$Rq,;BO4S;I!'Z}<!#C-&O5S;J!'gv06!%Mx$2Yo!tv$O2O1S;Kg02[7S;L!&;t$Mg02\D!sF%3S;!sp%O4!#_b$S;Ni3L1R!v2$LS;OO2!v+&;O!'\k;!'\S-Q4V!'\T7S;PO2S;Qf0!ss$NQ1=Q!vt$Q;Gf1!vj+;HQ!'`T'3!'`T$!$=k'!vP+Q!v<2!u|-1Q;KQ!uJ0Q!tB$!t9+3!t986!t9V4!t95!t#57!t#V5!t#2!u8%!t#29!t#V8!t#3!sT@9!sT0!ve&!sT<<!sT1!sL:=Q3{Q3|Q!'k^$8|O1!'k[&UO2S;RO3S;S!sj&S;T!$el'!su=!&Dd&;!{S$Q!{K+Q;7O3!t\B>Q3{Q!t>+!vf%ef0O1Q;TQ3TQ12Q8|Q12!sf;?!uD/!s^%R!tC+!#Va$f0Q2v!#RC$!tS?!sk%49!sg$S;U!u/+pQ3sQ1J!#5+$!s+$!~t9f0!~s+!t$+A!uU$U!t^/Bf1Q3mf0!t]2!}w-@!s[0Q4WQ4X!tO'{!tO3!s^-Cf0!t:64V!t:?BQ4V!s[,g02]M!~{$PfC!wE&!$=D$!se:DQ4V!vX,!y^$f!'|W$!wH2!'p&&fW!tZ=C!#4g02[!tD@!'s=4Q4;fDQ4>O2Q4?O3S;V!sA3AO2Q4DO3S;W!sA3FO2Q4GO3S;X!sA3IO2Q4JO3S;Y!sA3!'q8&S;ZQ4MQ!'og-F!~|62@S;[O2S;\O2S;]O2S;^O2S;_O2f0Q2[Q;VQ;_g02]gS;`!t5+!&R@$4=!'n^%!s2$O2dO3S;aQ4MeS;bO2S;c!#9u-^ES;dQ;4Q;bO2!}N$3nQ2XO1S;ef@Q;bO1!#=A%;eO2!+g?$3qQ;cQ;eO3!z,&;eQ3q!s@%f0!vs$!ym%!#`v&Z!y7$!s_$!}4&!sJ+0!t+&4?O2Q2XfVO6Q4;fE!wf$f0O6i3M1QpB213M!up$WQ;^Q!uk5@!uk-@!uk&f!uk%gO2S;h!#4-,!uf%g!uf+g02_OS;iQ1WQ!'x6+2E!sG%S;jf@Q;g!v#,j!v#/hQ;j!v#,j!v#0D!v#2!+h|+!v,,Q!tF2!{~$2O1!sd,0g02`]!|l$!sW$!sZ,CO2S;kQ4C!#d/%3q!#x3%3nO!'C&&4C!t<&12f0Q4C!s{'!#dT51!sV&4CO3S;!+MS=;l!$uDM!#d8=g02a:!y8$!&|k$S;mQ6JQ;m!$5&'!$s>L!u3%B!+cM$S;nQ;n!|a$!$rc-!&0P4B!%&Q~Q;kg02a]Q4C!$H]:56Q!#W+$o!x<$Q1@!ww$!s<'p!#Co$q!wQ>qf!%Je1!$@43:aQ1k!$?M3!$z8~!$1\'!''++!&<:z7?Q!&<:/!&72/!u/X!yh$;o!'Vc$!zI,!s[@;mQ!'ou'!w{$!$/G-!{+G!s+$!&2D'2Q!&=/$8CQ2>!$'0';oQ4Bf2f3O2S;r!yC%;r!t>%2!$&D?<!$%l%!&=?1hp,2HbO5!#mS~29O2O6O8Q2EfX!#8&'A!#8&$!#7},XQ;]!#7}5E!#7},E!#7}%s!#7}$tO2S;u!#7}3t!#:e+1UO1S;vf@Q;tO!#7d'v!#7d-uQ;v!#7d+v!#7d/G!#7d2F!#7d4!#:k$G!#:k2GO2Q1UfY!ug+F!ug4YQ;\!ug6H!ug-H!ug&w!ug%xO2S;y!ug4x!ug-QO1S;zf@Q;x!ug,z!ug/yQ;z!ug,z!ug0J!ug33!ug;J!ug3JO2Q1QfZ!ug+I!ug4ZQ;[!ug6K!ug-K!ug&{!ug%|O2S;}!ug4|!#;g&9f@Q;|!u_+49O2S;~!ub,}!+4d$!ub%49!ub09!ub+;~!u%&L!u%/f<!&6U-i3N3Hms!sA$N!'`Q$3!$1n$;!s25i3O4__rc!s4$OpB0!s:$P4Hinv!s4$P!|A'11!|A5012;i3Q3Hfr!sS$Q!sSER2H!#U\$R!sRC!s+$A!}h+!sL-12a000i3S1e!u-$Si3T5Hacc!uk%Ti3U4Hac!uK%Ui3V4Hsok!s4$Vi3W3Hfb!s3$Wi3X3Hv!s3%Xi3Y5Hpin!sk%Yi3Z4Hsc!$-T$Zi3[3Hs!sx%[Q3{!wC'2;Q3o!s3/!+5_Fng02boO1!#Mr40!sC%dMO1g02ej!#J,60Q;a!#J,%!s>3f!#J&%!s>3s!#J#%!s>3w!#I|%!s>3{!#Iy%!#\u0Q!+;>$;s!s/'w!s/'{!s/&!|5&O!|5-O!+9'$!sO&f!s/'aQ!+;z2Q4QO3!#]]/!+;N-!#[6&O2ei3\5C176'!wS$\i3]3B9!$5>$]i3^2B!$3C$^i3_4Esrl!s4$_i3`4Etop!s4$`i3a3Ebt!s3$ai3b4Eva!sO%bi3c3E!sN&ci3d3Rco!s3$di3e3Rcv!s3$ei3f3Rc!yQ%fi3g3Hop!{>$go").
Qed.
End AtB.
End FXG.
