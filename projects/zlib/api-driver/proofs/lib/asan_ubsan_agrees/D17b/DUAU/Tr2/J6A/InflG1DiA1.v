












From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflArmLib6b.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA1.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_InflG1DiA1 () := KReplay.lz_vm "#$FeC;9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr27LayoutA8amem_rngK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3C<!u[h3J6A;InflA_Tab1aBia_shadow_of_rangeC56Stdlib6ZArith6BinInt1Z3add!sC<>pow_pos_nonneg!sN<2lt!vv@1!s`>!ti>powI!s}+4Init5Logic4True00!s_<:pow!u%'4!sJ&9micromega9SatDivModCZ_mod!sP&!uZC6modulo!swCdiv!swJ3div!uU83and00K!sA72eq01!s[29Datatypes:comparison!v<>7!sL%eI!wx?!tM3!t3,4list01I!u~5:ZM!s1';!tB%!{9$00I!srA0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!tg8!sp22K!v>A!t[F7!#3O=N!t/>6option02!uCI3!tXE3!xz<8B!v|&!sH6!{k-CZ!sT$Checker_sou!yW?bool!},?!sF$1I!~t;0!tZA=!tZ0!sR6!|a&4find!#<jjShadowA3SHB!syr9!#:}'C!v/76eq_ind!#<MjD6A9!tG%Sym=!#<H+divK!#7g;!#;:<7div_pos!~GF3!#5q?!t1=Bdiv_lt_upper_bound!t<F6!{{E5!z?9or!#9g=3mul!vF,5Lists7ListDef6Forall02I9!wrZ2E16SymEx28sidecond00C!stgc_denot!y\n6Segs6a8s6a_segs!tu_9!tu%Tac3mkEC!#3>:3app!#=bA2!tUi6NoVal!uJj2F0!v;jF0'K!yro5!st_:!st%Expr4e!#;x@3nat!sEC1!tZp:!stp1!w<p1K4ELinuxProcessSemantics5Riscv5Instr;branch_!sX&!tNo3!stf6region01!#4L_MemRel<cell_read_at!#;J78!#;J$_r!#AGH!#9B<6of_nat!sF<9mod_small!#?=5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!vE9!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!~Z@0!#D99x00I45stdpp9bitvector;definitions2bv!#NQ=!#Gn&0C8!zcZ8PropExec3rdnC!#3Yh2zw!spked!#JbC1C!#3s9?!s<26BvBase=bytes_le_to_Z!#ELw6sh0_r!#CK6!#S|:!#LwD5Psatz!#C|7!sO82!tLN1!#F7?3!#GB<add_0_r!#D^B1!#Che9scs!#Ci%!#?Qg=!tj%_o!#58$!|Nd4getrK!~&D1!#KJ7!#^b$1!uPi7pins_ok!#Qt<prod00I!#?#n!#Rj=!t<$1!~pkvv!vDi8vb_go!#G%k8f!sup7rg!su$I!#@Wl!#WTB2!}[f7flat_ok!#LO<snd!t6f6sok!t5@fst!#8eJ>Riscv!sE+8store_ok!#BA<to!#BA?3sub!xti>symex_!t`'!#?&2Peano2l!#j{54Znat5Nat2Z6inj_leC!#4H?;bv_unsigned!#@|A7!#DF%!|Ej!{N&!|E]4LibA5ExecF6acc_in!sqg<rng_acc_litZ!#[b@mod!#F&73no!y:==mod_pos!#[4$!sMAneg!sM25!#E~$PreOmega1Z;div_0_r_ext!sL>mod!sL'!#>\M3!#?YJ4!#]$=3Pol!#vf>1Z!t6M5!sOK7!#_,E7!#Hh75False!#]1`7!{L%F7accs_ok!srg8run_accsC=!{K[!#z'3:InflG1DiA13FXG6idiD_C!~>i4RVal!sqi;entry_state!#8G;6length!w1g<symexF!#lx$!#b5t7s6a_rom!#WQe9sym!v6%!#\Rq;!stp7!stp9!stp6!#BGfs!z`$00K!srm1I!y5p!#k1f3runC!#`n?7Prelude5bvmap!#E,freg!#6@b!vw+_r!#l:k6reg!#?W^!#Ii0changed!stjsr_pins!vQf5sr_i!#I+ginv_ok!{9\!#B~,7mstepsF!#^8f4mkst!uUf4s_pc!snf9mem!#X8d!x'+_log!vC\7CatExec6wbytes!#_QRZ_to_le_!sc%:!wp[ZlibSpec6zmodel<InflateState7ZSWAP32!#NM<lor!sC<4la!$'m-!$-C50!#MP@5bv_eq!sJA4BvWf!ut\4D17b3J6U!um$ArmLib6b:zswap_execK!#h%:1!#n%;tra!~yh6sr_get!#Ec|5idi_E!t-~idi_DC>!t-{4Tail7di_memT".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac rg HR r tac := let A := fresh "A" in symex_reg HR r as A; rewrite A; tac.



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
Local Ltac sfo_sc_e := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn.
Local Ltac sfo_vb_e := cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac sfo_sok_e := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end.
Local Ltac sfo_sok_r := try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac sfo_acc_e := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.

Local Ltac zbase e :=
  lazymatch e with
  | ?x + _ => zbase x
  | ?x - _ => zbase x
  | ?x / _ => zbase x
  | _ => e
  end.
Local Ltac clear_divs_except H :=
  repeat match goal with
         | H' : context [_ / 2 ^ 3] |- _ => tryif constr_eq H' H then fail else clear H'
         end.
Local Ltac acc_fast :=
  lazymatch goal with
  | |- acc_in ?RNG (zw ?a, ?n) =>
      let ba := zbase a in
      match goal with
      | H : rng RNG ?lo ?len |- _ =>
          let bl := zbase lo in
          constr_eq ba bl;
          lazymatch a with
          | _ / 2 ^ 3 + _ =>
              eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ RNG lo len _ n);
                [exact H | reflexivity | clear_divs_except H; lia
                | clear_divs_except H; Z.div_mod_to_equations; lia]
          | _ =>
              eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ RNG lo len _ n);
                [exact H | reflexivity | clear_divs_except H; lia | clear_divs_except H; lia]
          end
      end
  end.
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
Local Ltac sh1 := match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                    replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep.
Local Ltac fin := try sh_rd; try sh_sep; try sh1; try side; try symexF_acc;
                  try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).



Definition idi_A : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0xb64)).
Definition idi_H : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0xb84)).
Definition idi_E : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0xecc)).
Definition idi_D : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0xf68)).
Definition idiE_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [idi_E] [].
Definition idiH_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [idi_H] [].
Definition idiD_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [idi_D] [].
Definition idiL_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_leave] [].


Lemma idi_skip : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (FA bits have nx : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> 32 <= bits < 64 -> 0 <= have < 2 ^ 31 ->
  0 <= nx < 2 ^ 63 -> 0 < FA < 2 ^ 59 -> FA mod 32 = 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 536) 8 nx -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 672 ->
  exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw idi_A) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw idi_E) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw nx /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have
    /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [11; 12; 13]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
Proof.
  intros RNG M R FA bits have nx H5 H17 H9 Hb Hhv Hnx HFA HFAa C536 FpF. unfold idi_A, idi_E.
  symexF s6a_segs idiE_C 11%nat [true] [RVal (EVar 35%nat)]
    [(5, EVar 32%nat); (17, EVar 34%nat); (9, EVar 33%nat)]
    [(32%nat, 64); (33%nat, 2^59); (34%nat, 2^31); (35%nat, 2^63)]
    NoRegions [bits; FA; have; nx] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAU.f_inflate + 0xb64))) M s6a_rom) R' HR Hfr Hms.
  all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DISK" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-DISK" T end; fail]|].
  split; [rg HR (13%bv : reg) ltac:(reflexivity)|].
  split; [rg HR (12%bv : reg) ltac:(reflexivity)|].
  fr_done Hfr.
Qed.



Lemma idi_head : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (FA bits have nx : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> 0 <= bits <= 31 -> 0 <= have < 2 ^ 31 ->
  0 <= nx < 2 ^ 63 -> 0 < FA < 2 ^ 59 -> FA mod 32 = 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 536) 8 nx -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 672 ->
  exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw idi_A) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw idi_H) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw nx /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw nx /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits
    /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [6; 10; 11; 12; 15; 17]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
Proof.
  intros RNG M R FA bits have nx H5 H17 H9 Hb Hhv Hnx HFA HFAa C536 FpF. unfold idi_A, idi_H.
  symexF s6a_segs idiH_C 14%nat [false] [RVal (EVar 35%nat)]
    [(5, EVar 32%nat); (17, EVar 34%nat); (9, EVar 33%nat)]
    [(32%nat, 32); (33%nat, 2^59); (34%nat, 2^31); (35%nat, 2^63)]
    NoRegions [bits; FA; have; nx] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAU.f_inflate + 0xb64))) M s6a_rom) R' HR Hfr Hms.
  all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DIHD" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-DIHD" T end; fail]|].
  split; [rg HR (11%bv : reg) ltac:(reflexivity)|].
  split; [rg HR (15%bv : reg) ltac:(reflexivity)|].
  split; [rg HR (12%bv : reg) ltac:(reflexivity)|].
  split; [rg HR (17%bv : reg) ltac:(reflexivity)|].
  split; [rg HR (10%bv : reg) ltac:(reflexivity)|].
  split; [rg HR (6%bv : reg) ltac:(reflexivity)|].
  fr_done Hfr.
Qed.




Lemma idi_dry : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (FA ZP nx0 h0 b0 ret : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw h0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw b0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA ->
  0 <= nx0 < 2 ^ 62 -> 0 <= h0 < 2 ^ 31 -> 0 <= b0 < 64 ->
  0 < FA < 2 ^ 59 -> 0 < ZP < 2 ^ 47 -> ZP mod 8 = 0 -> 0 <= ret < 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ZP 112 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 672 -> (ZP + 112 <= FA \/ FA + 672 <= ZP) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M ZP 112 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 536) 8 nx0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 264) 8 ret ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 416) 8 ((ZP + 24) / 2 ^ 3 + 2147450880) ->
  (forall y : word, FA + 536 <= bv_unsigned y < FA + 544 -> M y <> None) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 672 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ZP / 2 ^ 3 + 2147450880) 14 ->
  exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw idi_H) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_leave) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 536)) (Z_to_le_bytes 8 (nx0 + h0))) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (8 * h0 + b0) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ret /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0
    /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [5; 10; 11; 17; 26]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
Proof.
  intros RNG M R FA ZP nx0 h0 b0 ret H12 H10 H6 H9 Hnx Hh0 Hb0 HFA HZ HZa Hret AmZ AmF DZF Zz C536 C264 C416 WF FpF
         FpZs.
  pose proof AmZ as AmZ'.
  pose proof (ia_shadow_of_range (ZP + 24) ltac:(lia)) as R24. rewrite shadow_of_div in R24. unfold SHB in R24.
  pose proof AmZ as AmZ2. unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmZ2.
  assert (DZ24 : 0 <= (ZP + 24) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  unfold idi_H, pca_leave.
  symexF_open s6a_segs idiL_C 30%nat [false; true]
    [RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (ELit 0)]
    [(12, ELit 0); (10, EVar 33%nat); (6, EVar 34%nat); (9, EVar 32%nat)]
    [(32%nat, 2^59); (33%nat, 2^31); (34%nat, 64); (35%nat, 2^62); (36%nat, 2^64); (37%nat, 2^60)]
    NoRegions [FA; h0; b0; nx0; ret; (ZP + 24) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAU.f_inflate + 0xb84))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc_e. 10: first [ acc_fast | try symexF_acc ]. 9: first [ acc_fast | try symexF_acc ]. 8: first [ acc_fast | try symexF_acc ]. 7: first [ acc_fast | try symexF_acc ]. 6: first [ acc_fast | try symexF_acc ]. 5: sfo_sok_e. 7: sfo_sok_r. 6: sfo_sok_r. 5: sfo_sok_r. 4: sfo_fb. 3: sfo_vb_e. 14: symex_auto. 13: symex_auto. 12: symex_auto. 11: symex_auto. 10: symex_auto. 9: symex_auto. 8: symex_auto. 7: symex_auto. 6: symex_auto. 5: symex_auto. 4: symex_auto. 3: symex_auto. 2: sfo_pins. 1: sfo_sc_e. 7: symex_auto. 6: symex_auto. 5: symex_auto. 4: symex_auto. 3: symex_auto. 2: symex_auto. 1: symex_auto.
  all: fin.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DIDRY" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-DIDRY" T end; fail]|].
  split; [rg HR (5%bv : reg) ltac:(first [reflexivity | (f_equal; rewrite ?zalu_sll_small by lia; lia)
                                          | match goal with |- ?G => idtac "G5" G end; fail])|].
  split; [rg HR (26%bv : reg) ltac:(reflexivity)|].
  split; [rg HR (17%bv : reg) ltac:(reflexivity)|].
  fr_done Hfr.
Qed.




Section Trip.
  Variables (M : word -> option byte) (R : bvmap 5 word) (x hold bits have b P L : Z).
  Hypothesis H11 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw x.
  Hypothesis H13 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw x.
  Hypothesis H14 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits.
  Hypothesis H24 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have.
  Hypothesis H25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  Hypothesis H26 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hold.
  Hypothesis Hh : 0 <= hold < 2 ^ bits.
  Hypothesis Hb : 0 <= bits <= 31.
  Hypothesis Hhv : 0 < have < 2 ^ 31.
  Hypothesis Hbb : 0 <= b < 256.

  Hypothesis HP : 0 < P.
  Hypothesis HL : 0 < L.
  Hypothesis HPL : P + L <= 2 ^ 47.
  Hypothesis Hx : P <= x < P + L.
  Hypothesis AmP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng P L.
  Hypothesis Zp : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M P L.
  Hypothesis Cb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M x 1 b.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FpP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG P L.
  Hypothesis FpPs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).

  Local Ltac pre :=
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in H25;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range x ltac:(lia)) as Rx; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in Rx; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in Rx;
    pose proof (Z.pow_pos_nonneg 2 bits ltac:(lia)) as P0;
    pose proof (Z.pow_le_mono_r 2 bits 31 ltac:(lia) ltac:(lia)) as P31.

  Local Ltac post HR Hfr :=
    split; [rg HR (23%bv : reg) ltac:(first [f_equal; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.zalu_sll_small by nia; lia
                                             | match goal with |- ?G => idtac "G23" G end; fail])|];
    split; [rg HR (17%bv : reg) ltac:(f_equal; lia)|];
    split; [rg HR (12%bv : reg) ltac:(f_equal; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia; lia)|];
    split; [rg HR (11%bv : reg) ltac:(f_equal; lia)|];
    split; [rg HR (15%bv : reg) ltac:(f_equal; lia)|];
    split; [rg HR (13%bv : reg) ltac:(f_equal; lia)| fr_done Hfr].


  Lemma idi_step_h : bits <= 23 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw idi_H) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw idi_H) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (hold + b * 2 ^ bits) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bits + 8)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (have - 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (x + 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (x + 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (x + 1)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [5; 11; 12; 13; 14; 15; 16; 17; 23]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using All.
    intros Hb23. pre. unfold idi_H.
    pose proof (Z.pow_le_mono_r 2 bits 23 ltac:(lia) ltac:(lia)) as P23.
    destruct (sh_byte s6a_segs M P L x Zp ltac:(lia) HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF_open s6a_segs idiH_C 30%nat [true; true; false; true] [RVal (ELit 0); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (15, EVar 32%nat); (17, EVar 34%nat);
         (12, EVar 35%nat); (23, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^23); (34%nat, 24); (35%nat, 2^31); (36%nat, 256)]
        NoRegions [x; hold; bits; have; b] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflate + 0xb84))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_e. 7: first [ acc_fast | try symexF_acc ]. 6: first [ acc_fast | try symexF_acc ]. 5: sfo_sok_e. 6: sfo_sok_r. 5: sfo_sok_r. 4: sfo_fb. 3: sfo_vb_e. 12: symex_auto. 11: symex_auto. 10: symex_auto. 9: symex_auto. 8: symex_auto. 7: symex_auto. 6: symex_auto. 5: symex_auto. 4: symex_auto. 3: symex_auto. 2: sfo_pins. 1: sfo_sc_e. 6: symex_auto. 5: symex_auto. 4: symex_auto. 3: symex_auto. 2: symex_auto. 1: symex_auto.
      all: try exact Rk. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DISTH0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-DIH0" T end; fail]|].
      post HR Hfr.
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF_open s6a_segs idiH_C 30%nat [true; true; true; true; true] [RVal (EVar 37%nat); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (15, EVar 32%nat); (17, EVar 34%nat);
         (12, EVar 35%nat); (23, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^23); (34%nat, 24); (35%nat, 2^31); (36%nat, 256); (37%nat, 8)]
        NoRegions [x; hold; bits; have; b; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflate + 0xb84))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc_e. 7: first [ acc_fast | try symexF_acc ]. 6: first [ acc_fast | try symexF_acc ]. 5: sfo_sok_e. 6: sfo_sok_r. 5: sfo_sok_r. 4: sfo_fb. 3: sfo_vb_e. 14: symex_auto. 13: symex_auto. 12: symex_auto. 11: symex_auto. 10: symex_auto. 9: symex_auto. 8: symex_auto. 7: symex_auto. 6: symex_auto. 5: symex_auto. 4: symex_auto. 3: symex_auto. 2: sfo_pins. 1: sfo_sc_e. 7: symex_auto. 6: symex_auto. 5: symex_auto. 4: symex_auto. 3: symex_auto. 2: symex_auto. 1: symex_auto.
      all: try exact Rk. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DISTH1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-DIH1" T end; fail]|].
      post HR Hfr.
  Qed.


  Lemma idi_step_e : 24 <= bits ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw idi_H) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw idi_E) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (hold + b * 2 ^ bits) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bits + 8)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (have - 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (x + 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (x + 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (x + 1)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [5; 11; 12; 13; 14; 15; 16; 17; 23]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using All.
    intros Hb24. pre. unfold idi_H, idi_E.
    destruct (sh_byte s6a_segs M P L x Zp ltac:(lia) HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF_open s6a_segs idiE_C 30%nat [true; true; false; false] [RVal (ELit 0); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (15, EVar 32%nat); (17, EVar 34%nat);
         (12, EVar 35%nat); (23, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^31); (34%nat, 32); (35%nat, 2^31); (36%nat, 256)]
        NoRegions [x; hold; bits; have; b] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflate + 0xb84))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_e. 7: first [ acc_fast | try symexF_acc ]. 6: first [ acc_fast | try symexF_acc ]. 5: sfo_sok_e. 6: sfo_sok_r. 5: sfo_sok_r. 4: sfo_fb. 3: sfo_vb_e. 12: symex_auto. 11: symex_auto. 10: symex_auto. 9: symex_auto. 8: symex_auto. 7: symex_auto. 6: symex_auto. 5: symex_auto. 4: symex_auto. 3: symex_auto. 2: sfo_pins. 1: sfo_sc_e. 6: symex_auto. 5: symex_auto. 4: symex_auto. 3: symex_auto. 2: symex_auto. 1: symex_auto.
      all: try exact Rk. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DISTE0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-DIE0" T end; fail]|].
      post HR Hfr.
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF_open s6a_segs idiE_C 30%nat [true; true; true; true; false] [RVal (EVar 37%nat); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (15, EVar 32%nat); (17, EVar 34%nat);
         (12, EVar 35%nat); (23, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^31); (34%nat, 32); (35%nat, 2^31); (36%nat, 256); (37%nat, 8)]
        NoRegions [x; hold; bits; have; b; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflate + 0xb84))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc_e. 7: first [ acc_fast | try symexF_acc ]. 6: first [ acc_fast | try symexF_acc ]. 5: sfo_sok_e. 6: sfo_sok_r. 5: sfo_sok_r. 4: sfo_fb. 3: sfo_vb_e. 14: symex_auto. 13: symex_auto. 12: symex_auto. 11: symex_auto. 10: symex_auto. 9: symex_auto. 8: symex_auto. 7: symex_auto. 6: symex_auto. 5: symex_auto. 4: symex_auto. 3: symex_auto. 2: sfo_pins. 1: sfo_sc_e. 7: symex_auto. 6: symex_auto. 5: symex_auto. 4: symex_auto. 3: symex_auto. 2: symex_auto. 1: symex_auto.
      all: try exact Rk. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DISTE1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-DIE1" T end; fail]|].
      post HR Hfr.
  Qed.
End Trip.


Section Tail.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ZP hold nx have : Z).
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.

  Hypothesis H16 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw nx.
  Hypothesis H24 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have.
  Hypothesis H26 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hold.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis HZa : ZP mod 8 = 0.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hnx : 0 <= nx < 2 ^ 63.
  Hypothesis Hhv : 0 <= have < 2 ^ 32.
  Hypothesis DS : S + 7176 <= FA \/ FA + 672 <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 672 <= ZP.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis AmZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ZP 112.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 672.
  Hypothesis Zs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M S 7176.
  Hypothesis Zz : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M ZP 112.
  Hypothesis C352 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 352) 8 (S + 40).
  Hypothesis C328 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 328) 8 (ZP + 96).
  Hypothesis C480 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 480) 8 (S + 8).
  Hypothesis C504 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 504) 8 ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis C488 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 488) 8 16209.
  Hypothesis WF : forall y : word, FA + 536 <= bv_unsigned y < FA + 544 -> M y <> None.
  Hypothesis WS : forall y : word, S <= bv_unsigned y < S + 7176 -> M y <> None.
  Hypothesis WZ : forall y : word, ZP + 96 <= bv_unsigned y < ZP + 104 -> M y <> None.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FpF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 672.
  Hypothesis FpS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis FpSs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG ZP 112.
  Hypothesis FpZs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Local Ltac pre :=
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in H25; pose proof AmS as AmS'; pose proof AmZ as AmZ';
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (ZP + 96) ltac:(lia)) as R96;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (S + 8) ltac:(lia)) as R8;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (S + 40) ltac:(lia)) as R32;
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in R96, R8, R32; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in R96, R8, R32;
    pose proof AmS as AmS2; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in AmS2;
    pose proof AmZ as AmZ2; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in AmZ2;
    pose proof AmF as AmF2; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in AmF2;
    assert (D96 : 0 <= (ZP + 96) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (D8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (D32 : 0 <= (S + 40) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).


  Definition di_memT (M0 : word -> option byte) : word -> option byte :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 40)) (Z_to_le_bytes 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ZSWAP32 hold)))
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (ZP + 96)) (Z_to_le_bytes 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ZSWAP32 hold)))
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 16190))
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 536)) (Z_to_le_bytes 8 nx).

  Lemma idi_tail :
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw idi_E) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw idi_D) (di_memT M) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [5; 10; 11; 14; 15; 16; 17; 23]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using All.
    ltac2:(KReplay.run1z (kr_t_InflG1DiA1 ()) [] "#6llp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp'2p'3p,3AmSg0000S10p,1Sg001HS11g001fS12Q!s%$g002KS13Q!s7'!s%-3Q13g0030S14O1O1S15O1S16O1!s4%7!s/'8!s/%O1S19O2S1:!tL$ZQ10p,2ZPQ11Q17O1S1;O2S1<g003US1=g005?S1>!sK,!tO5!tG&?O1S1@O1S1AO1S1B!s<%CO2S1Dg005\S1E!sh'!sY&F!s6$!si,GO2S1Hg006DS1Ig006`S1JQ1FO2S1Kg007>S1LQ1JQ1GO2Q1IQ1Jg007ZS1MQ1F!s<$S1NO2S1OpB1!vw$P!s/'QQ!sa&!st$Rg0087S!w:$8SS1T!sf%f1O3pB0000i202HapB0120S1UQ1RQ1S!si'!t1$V!t$%pB1!sI$WQ1EQ!uI,!s%%!wT$XO1S1YO1S1ZO1S1[O2S1\Q1K!st'[!uB'Q!u=&!sH$]O2!u1'^!s/'_!tU'!t}%[!t},!tw'`!tw1!sk+!tt'ag0097S1bp,2FA!x@7!wR&cO1S1dO1S1eO1S1fO1S1gO2S1h!t&%!sf$O2S1i!t:'!sD$j!s4%g009hS1k!t4&!sA$lO2S1m!t]+!uG$n!vS-2Q!vC%oO1S1pO2S1q!vC-p!vC3!sH$r!vC,s!s/'t!vC1p!vC5u!vC1r!vC3vg00:HS1wp,1S!x\&x!um'1SO2S1yQ1V!ua+;9S1z!sR-{!sw-!ta$|!u]'!v#$}!uM$j!uE1!s@$~!uE+2!sb'21!uE1g!uE422!uE1~!uE223!zX73!x[-24O1S25O1S26O1S27O1S28O2S29!wH,28!wH2!sH%:!u%,;!s/'<!u%028!u%5=!u%0!sk,!u%'>!u%46!tx%?O1S2@O2S2A!ti-@!ti3!sH$B!ti,C!s/'D!ti1@!ti5E!ti1B!ti3FQ1b!xZ%1Q!|&$2GO2S2HQ1y!sZ'GO2!wS'k!sQ$!sI%IO2S2J!y002K!{g1fO1S2LO1S2MO2S2N!uZ-M!uZ3!sH$O!uZ,!#5@&2Q!uZ1M!uZ5R!uZ1O!uZ3S!uZ$!#8A&dO1S2TO2S2U!~Z+ZPO2S2!{i&Q!sD%W!uk-2ZP!s<&XO2S2Y!ul1ZQ1w!t-&NO2S2[Q2V!|_+Q1z!sB/\!|[22]Q1wQ1>!vw%!t1$^!sQ&_!t]'^O2S2`!sx/Q!sK+aO2S2b!sy1cp,2Hhg00;VS2d!u['4holdO2S2eQ1I!s5&!vK$S2fO2S2gQ2dQ2eQ2fQ!s['Q1DO2S2h!wp$DQ1rO2O2S2if0!sO%p,3Hnx!sU+p,2nxO2S2j!t0$2nxQ1]O2S2kO2S2l!t-$jQ2kQ!sh%jQ2kp,3Hhv!sh-4haveO2S2m!tt&ave!~c$S2nO2S2o!sl$mQ2n!sl&mQ2nfCg00<1S2pg00<KS2qg00=1S2r!u;$FO2O2Q1KeS2sO1S2tQ2PfGQ!s3%uQ2CfJ!s3&vQ2;fM!s3&wQ20fQ!s3&xQ1sfU!s3&yQ1^fX!s3&zQ1Pg00=RS2{g00>0S2|g00>PS2}O1g00?<S2~Q!s3'\S30Q2{f1O2S31g00@:S32Q2{!sE$@XS33g00A<S34!s;'AgS35g00BFS36Q36g00BfS37g00CFS38Q!sQ&Q35Q!sG$Q!sB%jS39!sB:DNS3:Q!u#$E9S3;Q2{Q1JO2S3<g00E\S3=g00FCS3>!sA$4O2S3?O4g00FfS3@O7S3AQ!t,9Q!t$$Q3?Q!sk$GFS3B!s7$!t4%FO2S3Cg00GiS3DQ27O1O3S3EO4Q!s~%FO7S3Gg00HGS3HQ36O1Q!u[9!tOB<g00HiS3Ig00IPS3J!te'!tW%CO2S3KO3S3L!tJ+M!syBLQ3=Q!uE&CQ3DQ1o!u5%N!si&O7O8g00J3!sl,7O2S3Og00JUf0f2Q!zd$KGS3Pg00KgS3QO2S3Rg00LGS3SQ!s>$Laf0f2O2Q3QO3dg00MM!wj%f1O3O4S3Ti214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124Q2{!}'$IQ1Jf0O2S3UQ1If0Q2:O2S3VO2S3W!~f->f1!vO&XO2S3YQ1IQ3X!~p&!#6l,4f!#HP$p,2HZO2S3Zi257__arith!tW$5i268__sat524!s8$6i27!s8'2!s8$7i28!s8&19!s8$8i29!s8'6!s8$9i2:!s8'!sn%:i2;!s8'!sn%;i2<!s8&0!sn%<i2=2H4!u{$=i2>2H3!s2$>f1f0O2n20010!s#$12!s/&i2?1a!sc$?i2@2H2!sW$@i2A2H!vl%A!sc=!s^'B2H!#:M$Bi2C1H!s1$C!s]ED!u4'5!s8$Di2E!s8'!u|%Ei2F!s8'7!s8$Fi2G!s8'8!s8$G!up'H!v<'!t-%Hi2I!s8'1!s8$I!vT'J!s>'3!s8$J!v~'K!s>'!t^%K!s+$9i2L!s>'!tR%Li2M!s8'!tR%M!s+$8i2N!xX'!tR%Ni2O!s8'!tR%O!s+$7i2P!s>'!tR%P!s+$6O2!zT%g00MlS3[g00O?S3\Q1DO1S3]!#?=$3]!#E_&!#J0'XO1S3^O1S3_O1S3`O2S3a!#8g$=Q2^!#@G%!s>%b!#@7+3`!#@7'3a!#@+'3c!s/'d!#@+/3`!#@+33e!#@+/!sk,!#@+%3fQ1HQ1QQ1UQ1WQ1\Q1_Q1`Q1aQ1hQ1nQ1qQ1tQ1uQ1vQ1xQ1|Q1}Q21Q22Q23Q29Q2<Q2=Q2>Q2AQ2DQ2EQ2FQ2HQ2KQ2NQ2QQ2RQ2SQ2UQ2ZQ2[Q2]Q2_Q!#>d%Q!#>612`Q1I!v-$!#>'$3g!#>'2!#=^,!sC%!#=^-!#=5,!sC%!#=@$tQ2PQ2uQ2CQ2vQ2;Q2wQ20Q2xQ1sQ2yQ1^Q2zQ1Pf[!#<C$3hQ3cQ2{Q2|Q2}O1Q!#</%Q31Q!#;s%Q33!#7O8GQ!#9'`Q3IQ!#8y12TO2S3iO3S3j!#8y'k!soBjQ3=Q!#8f/Q3OQ3T!{-$!{R%!#4T$3!#79+!#6r3!tH%lO2S3m!{?$l!#6r91Sp,2HSO2S3n!s|$5i2Q!|P'!#32$Q!|P%!|n%!}F%!s+$!#5p$:!s+$;!s+$<!#5v$!#5pB!sR$?!#5e$!#5_H!#5Y$!#5TH!s+$D!s+$E!s+$F!s+$!#4|%!s+$H!s+$I!u0-J!uB-!#4L%!s+$L!s+$!#44%!s+$N!s+$!#3t%!s+$!#3h%i2R!vV'!#5<$R!s+$Q!#4$&Q3[Q3\Q2^O1S3o!#3v%oQ!#3S+!#IC%!#W3-24O1S3pO1S3qO1S3rO1S3sO2S3tQ3bQ3dQ3eQ!~h~!~hW!#4^%tO2S3u!u[$t!~s+v!~s?v!~s?v!~sUQ!~l~!~lW!x#%wO3S3x!~l+y!soBx!~lg!tH%zO2S3{!wX$z!~l6Q!~_'!zu%!{;%!{M-!~S~!~S~!~S~!v>+!~G93tO1S3|!~G&|!~G&g00PXS3}!wn$]!#Gu&LQ3[f0!sQ$f0!sP&i2S1z!ut$SS3~f2Q1>Q1zQ1D!#Tp$40!#c=6!s%A3!s%@ZO1O1S4!#j@%!s$IS42!s,%3O2S44g00Q4S45Q1DO1O6!v-,44!u~%44!uT$S46O2Q!u|&oQ!uU'2aQ!so%7Q45Q2^!sj27!sj&7!sj&8!sj,|Q!vA-3t!vA&9!su&:Q45!wV$!su0:!su&:!su&;O2!#nK$Q!#m-+<!s/$F!#m7$!#gP83Q3pO1S4<!v61=!xZ$RWS4>!}A&40O2S4?!tB$0!#E>225!s]%@O1S4AO2S4BO2S4Cg00S2S4D!xf%Q1w!uT,EQ3u!#Z{+49O2S4F!#Zp/4G!#8h/!#9$/!#8t4!#8hnQ1w!zh,HQ2hQ1VQ4?!tl1I!#965h!#8p=!sC%!#8p9!sC%mQ2nfD!#D;$4JQ2PfH!s3&KQ2CfK!s3&LQ2;fN!s3&MQ20fS!s3&NQ1^fV!s3&OQ3cfY!s3&PQ1Pp-0!#9FY!#9;9Ag00SSS4Q!sE7f3O6S4RO7S4S!#:,+M!#8QBi2T4__p!#Pr$T!u%'dQ3Uf1O2S4TQ3Y!#8G-!s+$Tf0!#_c$ZP!#Tz$4U!#T?,3S4V!t1$5S4W!#5J,P!#5n,!#64$!#6F$!#6X$H!#8h~!#8h~!#8hrQ4EQ!}B~!}BC4HQ!|z71O!|z>!sC%!|z:!sC%!s1$!|s$Q!|l$Q!|e$Q!|^$Q!|W$Q!|P$Q!|I$!|C3g00T7S4X!{\&!|M'!#B4B!#_+1!#{|&O3S4Y!#A[%!|+;!u,$!s1$5S4Z!wf-!{+~!{+~!{+~!{+9S4[O4g00TUS4\!#:-%4BQ4[!{EUEQ1FQ!#;,$]!#Y&+4A!#Y&'4!#td+4!#~6&4!#~604A!#Y&34!#~604!#td24a!|V0!|t6!|hX-0!#8fZg00UAS4b!#9&N4R!|4B!#h}1;O2S4cO3S4dQ3I!s<&!#AN$e!#Ju'!t;<!#:784O6S4f!tVA!t=&E!#L%+7!#:c+!#jKCg00UeS4g!sp$Y!~S04@!~N%hO3S4i!t,'!#;[A!#;S$i2U4__p!#ea$U!x#+g00VHS4jQ2df1!yS$>f0!vX&k!vJ$O2Q2df2Q1LQ4kQ2:O2!#Td$IQ3Xg00VbS4l!{v%O2S4m!#Mp0!#<O$!s+$Uf0!t-$!#I0p!s%5!sk72L!#I22n!s71!s$US4o!#{L%Q2V!s0$fJO!#jt$!#hH%!s+$!#4a~!#4a?i2V!#Z2&!sJ%Vi2W!s8'!sn%WO5O4Q2dQ4?Q4CO2Q4>Q2bQ1IQ2a!x=&pQ4D!#|$$!#5@S4]Q4_Q4`Q4a!#=kk4HQ4I!#Yw;`!#Gg>`!#Gg>`!#=kBfR!#G1%qQ4^Q4OQ1^Q4PQ3cf\!s?&r!#GJ^!#Fc-k!~-I!t:&4TQ3m!#FQ;1S!#FP%s!#cu+3S4!#u6$!ze%V!yK-P!yu-!#>L~!#>L]S4u!s/$!|l~!|lG!s+$!vY%W!|$~!|$j!#Fm~Q!{y4Q!{r$Q!#E>%!yv~!yvyv!s/$!yv~!yvSS4wO4Q4\!#7-&BQ4w!z2`!#D7j!z2/!#D7\Q!#D2~Q19O2S4xO3S4yQ3IQ!#D#F!#CdBy!#Cd3S4z!#CgIjQ3=Q!#CAQ!s+$!#C9+Q!#C43!uZ${!#C43{!#C4'S4|!#ua%!#C#D4o!$Ey%4}Q1yp,1SfL!#@g~!#@gR!s+$!|%&!#@O&2bQ4p!#@O$4FQ1IQ49!#@O%~Q4D!#an$!#7M~!#7MK!#W<?3u!#s&>u!#s&>u!#7MZ!#@Agy!#@AS{!zB5Q!#?}~!#?}~!#WK~!#WKN!s+$!#9&&50!{V~!{VXQ!#<H~!#<HY51!#<H$!#3#%BQ51!#<H~!#<HK!#YYhQ!#:4Kx!#:4f!#9Y$z!#9YB!#9M+M!#9M~!#9Mf4FQ4~O2g00W?S5!s-$`S53g00XnS54g00Z:S55p,1Mg00[Up,1Rg00\_!#YO$]<S56Q2{!#v>$!s1&!$Ok$!s3$Q3t!s/&1D!s/&47!s/&2^!sW'2nx!sb,ave!xv${O1O3!s$1S57g00]\S58O3g00^iS59g00`2S5:O4S5;O3S5<g00a<S5=g00bJS5>g00cXS5?Q!s%~?g00d7S5@O1O1S5AO1S5BO1S5CO1S5DO1S5EO1S5FO1S5GO1S5HO1S5IO1S5JO1S5KO1S5LO1S5MO1S5NO1S5OO1S5PO1S5QO1S5RO1S5SO1S5TO1S5UO1S5VO1S5WO1S5XO1S5YO1S5ZO1S5[O1S5\O1S5]O1S5^O1S5_O1S5`!#]6/4@!#[4'5aQ5GQ5>!uI'!sT$bO1S5cO1S5dO4S5eQ56Q53Q!v{$dVS5fQ5d!$gz$5gQ43!s_$@O1g00edS5hQ1JO1O4S5i!s_%g00g2Q3Qg00h@Q!sF&Q!sN-j!t/+Q!tx213Q3q!#]3,5k!t}-!tp$lO1S5mO4S5n!t<+i2S5og00j@S5pQ5fQ5m!t}&qQ43!$^z%!$$u%5rO3S5sQ5p!uK$JQ2TO3S5tO2S5u!tf-q!u_-!u2/v!sJ'o!si$`Q5k!$#981dO1S5w!#_R/5xO3S5yQ!t=%z!u}<3_!sY,{!ww1!uv$|O1S5}O1S5~O4S60!so'j!tk-y!tn$m!uY+61O2S62!wA=ZO1S63O1S6!$d;$65!tH'|O1S66O4S67!ut066Q1J!sk$4O1O3S68Q!t4%9!sM,68!ud%6:!tH,!s^%!v{56;!u?4!y88^!vq-6<!tt$h!xT&!wH0!s+$63!wI/!sZ%=O1S6>O4S6?Q2|Q53!u5%@O3S6AO3S6BO3S6CO3S6DO3S6EO3S6FO3S6GO3S6HO3S6IO3S6JO3S6KO3S6LO3S6MO3S6Ng00kLS6OQ!#6Q$Q1>!#68%aO2S6PQ5GQ3tQ3tp,4C352g00l\S6Q!#6H%2{Q3S!s2%f0O!#:I$S!#Ik~!#Iki!u&&Q3tO3S6R!#Iy=!sC%!#Iy9!sC%!#ZHW!#?BA!#>x@g00m:S6SQ!$=0'!$<TE!uj$1>f0!$<N$6TQ6TO3!#>m$!$H%$O!sa%!#J'~!#J'~!#J'~!#J'SQ1kQ3t!$65%4lQ2Tg00maS6UQ5GO1S6VO2S6WO2S6XO2g00nAS6YQ3tQ6Xg00ndS6ZQ2dQ!$Ej'6XO2S6[!$=L$!$F$+!t-,!$M[$6\O2S6]O2S6^O2S6_g00oOS6`Q3uQ6[!s+$^g0108S6aQ3uQ3uQ2pp-0Q3uO2O3g010^S6b!z_${Q1IQ2{f0i2X1x!wO$X!s9%Q2{g011CS6cQ1I!wc%O1i2Y1y!sM$Y!sS%S6d!|u%Q2p!}%%O2S6eQ6XQ6]g011aS6f!t9&!s%/1M!tE$!t@&!s19!sJ$!s%$p!t\%2GS6g!tj+2jS6hQ1M!tj&4O2i2Z1m!sc$Zi2[1n!s1$[Q1FQ1F!tn&1FO2Q6WQ6\Q!tf84l!tfE!sJ$!tf+Q!ta'Q6hQ4l!t\,!tW%!tR&!x+$!sW&!x5%iQ6V!yK$13NS6jg0143S6k!tY,6UQ6U!tQ:6k!tK'Uf0O1!t;&XS6lQ5GQ2TQ6iO<S6mOBOBS6nO<O6!#7[~!#7[?!$&{$!zu%o!$&{+6\!$&{'6!%&3+6p!s/'q!$&{/6\!$&{36r!$&{/6!%&326s!#8~L6_!#8p>_!#8p>_!#8p-6pQ2uQ2PQ4LQ2CQ4MQ2;Q2xQ20Q2yQ4^Q4PQ1^Q4rQ3cf_!#u;$6t!#8}E!$O|[!$O6H!$%D,2LO1S6uO3S6v!$OLU!$O7'2O!$O7;i2\!#{z&!#75$\!#6W,R!#7%,!#7A$!#:/-!#7}$!#:/>1!#:/M1!#:/M1!#:/~!#:/f!s+$\i2]!vz&3!tv%]O4O3O6O8g014RS6wQ2~g014lS6xQ3DQ1d!#E^&yQ6y!x1$Sg015OS6zQ6yO1S6{g0161S6|!#Dr%g0177S6}Q1>g018AS6~Q5;Q5`O2S70Q5aO2O1S71Q5GO4g019KQ6yf0O2S72O3!#@7$g019mS73f0O1Q!sf&dO2S74O3O2i2^2bs!wN$^O2eQ54!#F=&5;Q5eO4eQ52Q53Q5<Q5iQ6Mg01:jS75!sM&!$]O$9Q3tp,2Zs!#F/~!#F/h1y!#yC>y!#yC>y!#ht~!#htC!$\dE?!$\K&76!#^CHS77!#iL+1L!$x{$!#^<5S78!#iV~!#iV~!#iV~!#iV\79!|8~!|8k!%6'$9O2S7:!|C>!sC%!|C:!sC%!#O>X!|=2!$JPU4!#O;B!tn$!s1$!{>~!{>~!{>~!{>Y;!{>&!$nbL!{>~!{>:L!$q#'!{B$<!$a<$7=!{J?=!{J?=!{JS1P!#Ep$!$\Dr4RQ3FO7S7>!#9-H!$+:%!#Ek,3_O1O3S7?!#p[P!$\Y&f1Q3VO2S7@!$'e%1!w'&A!%$V2!$=@-!%J6'!$==-7B!t6$!}N~!}N~!}N~!}NYC!#9f~!#9fh2dQ1L!}N$3tO2S7D!#Z7%7<O2O2S7E!}V?E!}V?E!#b:z!$xoV?!}%$!$xV'7F!#z{Gy!$7^,!#P-B!vg$f0Q6TO2S7GQ1IQ6TQ4{!#P5%!#c'~!#Oz~!#Oz~!#OzcO:Q6wQ!#O@,Q6{Q!#O-'Q6}Q1>!#N<&gO2S7H!$Z$$7IO1S7!#o|'O4Q!#Nx+Q!#Ns0!#p>%2S7KO3S7L!#\z%!#Nu5i!#Nu0jQ6L!#_|&JO2!t''KQ7KO3!sb3jO4eS7M!se-nQ6KQ!#o=5kO2S7NQ5GQ1DQ1Dp,4C328Q!#o8$1DQ!#jH+D!#o8~!#o8x!uI$O3S7!$JZ>7!$JZ>7Of!#o8~!#o8:LQ6SQ!%J~'!#o3O1CO2S7PQ7P!#o3-2ZP!#o4~!#o4~!#o4~!#o4^1DQ6XO2Q6Y!s1%Q!#n_$!%XE'6XO2S7!%,,%!s<,]O2S7RO2S7SQ6`Q2hQ7Q!s+$RQ6aQ2h!s%$pp-0Q2hO2O3Q!#n:2!vP$XQ1IQ6d!{H%!~u'DO2S7T!#mc$Q!#i=~!#i=E6oQ6qQ6rQ!#g~N7S!}^?S!}^?Sf!#g~YQ!#gw~Q!%UpH!#gaX!%ST&!#ga6!$W^$!~J%!#gU~!#gU~!#gU~!#gUY!s+$!#gI'!#>kE70!#<Q%UO1S7VQ5G!#>[>mO2S7WO3!#>S<n!#>S0uQ6JQ!$,T-4!%t%$>Q40Q5rO2S7Xf0!%kO%>!sJ$TO2S7YQ44!yK%!#=ec!$Z#{!s%;Q2!#yw,56Q2}g01<FS7Zg01=2S7[!#jN$=[S7\!sJ$JO2S7]Q!s?$Q!s:&GO2S7^!s4'!#C>%2S7_O3O3g01>DS7`O2S7a!t2%Q7Z!sg1IO2S7b!s:'!sp+DO2S7cO3O3Q!sf%d!sf4b!so1HO2S7e!s:1EO2S7fQ7cO3S7g!st-h!st4!uN+!si+fQ7_O3S7i!s^-j!tT=e!tC'FO2S7k!s[-l!s['!s/b!tK+h!vj:KO2S7m!vj4@O2S7n!t_-o!sf'!s/t!xT+d!s/4a!sJX!s/b!u`}j!s/F!v>>a!snO!s\-!#<K%!$Ig2!s$~!s$8S7p!%40+1?0S7q!z2$!s+$!#hj%f2Q!%pz$4O2S7rO4f1!s7&3O2S7sO4S7t!#>YC3!#VTU!%PE-!%pO$?O2S7uQ3KO3!#J''!#?X&!t0\!%6%,!sr&76O8S7vO8!t+D!%,>O6O6S7w!#YAD=Q4h!#A8'S7x!tTC!$k4Q!tk97O6S7y!$kOG!wR%!%9c%2S7z!%0U&=O2S7{O3S7|!$k_/S7}!$kb<!t@A!t#%oO2S7~Q3IQ7z!sz'80!uA;8O6S81!v[$82!v[~!v[,9O6S83!v[G7uQ4cO3S84!$nyI!sz@!v2&u!{#'!tm::O6S85!v/%6!v/~!v/,;O6S87!ydN!&3>%2S88Q4xO3S89!v?m88!yK+:!u$;<O6S8;!vB%<!vB[!tY?!x`%!z~+!u-B|!xG0O7S8=!tc}!v>+!sSB9!tc4>!tcx9!vHT!xP-?O7S8@!#7`Y!#8}C=!uv,S8A!yc;=O6S8BO7S8C!tW}!uj-D!tW;>O6S8EO7S8F!v0~z!#4-A?O6S8GO7S8H!tT+!y/W!$~G15rO2O3S8I!#>f+88Q3wO3S8J!ySH!s[&JQ3iO3S8K!#?W,?Q4eO3S8!&-T'8MO7O8!s$7!%W#B_4__x!#Pk$_i2`4__x!sB%`i2a4__x!#yh$!&J7$!$kK%i2b4__p!sN%bi2c4__p!sN%ci2d4__p5!s4$di2e4__p6!s4$ei2f4__p7!s4$fi2g4__p8!s4$gi2h4__p9!s4$hi2i5__p1!#_$$i!#PtM!%jj'3Q1C!%D$$!%_^%f!#Yp'S8N!s/%Q2df5Q1If1Q4BO2O2S8O!%$}%7!#|>%4Q4=O2!%$z+!%$A$f4O2S8Pf8!s[%Q!s[&:!s[&6!%Eh$8R!s^46O2f;!s[%S!s[&=!s[&5Q19!t865O2f>!sX%T!#V2'f8!t0$f7!#V-&f7!#@p$8U!tb'V!sS,9!sS519O2S8Wf9!sS%X!t$09O2f9!sS+9!t$&Y!t$'Z!tk$IQ1Jf;O2fCO2S8[!s:,:O2fEO2S8\!s:,<O2S8]fGO2S8^!t:,;!|5$Q1>f<!$Z8$8_!#XO'8_Q2T!sC%;!#qq$8`O2S8!$$d-!s+_!$%H&_!s+$`!s+$a!$sB-!s+$b!s+$c!s+$d!s+$e!s+$f!s+$g!s+$h!s+$i!%_}&FAQ2BO2S8bQ4sQ4UQ1LQ7<!%@g$8c!&G\&!&V`&!y>$d!sD&eQ!&E8%!#rQ%!w?%f!sD&gQ1iQ4?!%`{&FAp,1SQ40f2fKfLfMfNp,3DZF!s+$Sp,2DSp,2HZp,2HSp,3HFAO!#_i$!$uX~!$uXW!#^0%1JO2S8hg01?NS8i!%qO$8jO6!#^k+!#_e%qO2S8k!#^v$8lQ1>Q74!se&m!yY+74!#_&$8n!yg$!%P-$S8oO2!#`<4u!#`<0vQ6IQ!$G[,!wr%Q1Dp,2Zz!$'b~!$'biV!#ke=!sC%!#ke9!sC%!#vEW77Q78Q!%hN&!xN-!#tk~!#tk~!#tk~!#tkH!$EK~!$EKn;O2S8p!z2>!sC%!z2:!sC%!$EK~!$EK?c!#Bn'!$EK98p!$EK~!$EK~!$EK~!$EKZ!$EH~!$EHk8d!$E<$8q!{;?q!{;?qf!$E<~!$E<6!$DuKdQ3IQ!$DbX!$DX-!~T$r!$DXC2ZPO2!%zB/8s!t-$!#8r~!#8r~!#8r~!#8r~!#8r~!#8r=!$DW%2ZP!$-w$8t!$00%8d!#Jp$!%Jg>8!%Jg>8uf!$DX~!$DXW!#TC+v!sVBLQ3=Q4d!#a|,!$DXJ7PO2S8wQ1IQ7PQ4k!$DX0!$8P~!$8P~!$8P~!$8P]!$DYD8oO1S8x!$DC2!$Cy>v!#K60zQ6H!$+L7!$CB%xO2S8!$m@$8zQ1LQ7YQ7NO2S8{!$+Ig!~f~!~f,!uJ%8yQ3tO2Q8{O2S8|!~Y?|!~Y?|!~Y`!~\5!#yO$!#y4$2O2S8}f!#D}'O4S8~!%aOZ!#guD!$lw'!#bAI7{O3S90!#h'091!#xt,!#cHfxO2S92O3S93!t8$!#c=H!#c/1!sr&kO!so$4!#5B'!#?ZG_!wq&!yO%7A!$56+f0!#Xk$95f1O2S96O2!#\E+1!u2&7Q1>f2!#\H$98!#Um'98!#\H'1!$7Y$99!$<E2!s+$_!&Y,'FAp,2DSO!&bG$!$T/~!$T/~!$T/~!$T/SQ8hQ!#Zy070!w~&:Q!#Zc&8nQ7U!#ZM6z!#6=/60Q6G!$RQ6{O2S9;Q5GQ2^Q2^p,4C480!#6g%2^!zb$S!s2%!$RQ~!$RQx!uI$O3S9<!#6B=!sC%!#6B9!sC%!$RQ~!$RQ7jQ6SQ!&dV'!$RQO2TO2S9=Q9=!%B^~!%B^~!%B^~!%B^l2^!$RP'!s1$!$RP&!&lj&6XO2S9>!$RP%!s<+]O2S9?O2S9@Q6`Q2`Q9>!s+$?Q6aQ2!s8$!$RP%`!$RPD!{G$!%=q&^O2S9A!$RP~!$RP~2fQ9@!}]?@!}]?@f!$RP~!$RP\!&oGG!$RPX!&o2&!%;3=!s+$!$RPn!~P~!~P~!~Pf!s+$!$RPX{O2O1S9B!$RMA~O2S9C!$RM=60!$iz3FQ!$iM-62Q6E!$h{/4jQ!#Lz$1>!s8$TO2S9D!#M,$9E!#M,~!#M,y1DO2Q9EO2S9F!#32>F!#32>F!#M,q!#Lfx!$/8'4cO3S9G!#Lt0!#L9c!#Kx$!$0E+KO3S9H!#M{M9H!$0E$9IQ3IQ!#K~`8rf0O2Q!#Kj,!#K`&1CO2S9J!#K`+!'DH$Q!#KV>!#~;+3DZF!#KX~!#KX~!#KX~!#KX[!#3N$1JO2S9KQ8i!'2P$9L!#Kk'9:Q1>Q7W!sJ&M!$#P+W!#4,%N!#Kv862!#Kv07Q6D!#Kv565O2S9OQ5GQ47Q47p,4C504!#5L%47Q!#G3'47!#Kv~!#Kvx!uI$O3S9P!#53>P!#53>P!#Kv~!#Kv:8LQ6SQ8!$wIW43O2S9QQ9Q!#Kv+Q2a!%'P~!%'P~!%'P~!%'PZQ1kQ47!#Ku'!s1$!#Ku%1!&aS$7O2S9RQ!&yG$!#L$$S!#L$$!s<,]O2S9!}y$UQ6`Q9RQ9S!s+$TQ6a!s/$R!#L$%9R!#L$D!{Q$!#L$%47O2!#K}~!#K}~2fQ9U!}d?U!}d?U!#K}~!#K};!#qpU4eQ3I!~@,S9V!~pD3=!#|-+S9W!#@>,!$K2Z!tO0X!tOG!#MpQ!$DA%3Q9QO2S9YQ1IQ9Q!$$u$9Z!$Db'!'2i&!#4i$[O2S9\!sQ$[!#NK5f0Q2afjO!t;%!$y{~!$y{~!$y{~!$y{~!$y{765!#NQ$]!#NQ@66O2S9^!#NQ>7!#@C09Q6C!#N?2!#A5$47!&+L'2S9_f0O2S9`Q1LQ9D!sF'JO2S9aO!$z$+!#@c-!#B=%_!#Lq$!s^$f0O!$zT~!$zTT!#5|-!$P^L!$o|%!$wj7_O!$uF'9b!sP'!$sx3!sA,l!sJ4!$x14^!s/'kQ7f!$oo$!t0&c!sv'c!sv4!s/=!tK+!s/>!tT,m!uS-!$ws,9!uA+d!sY=b!$zr,!s/%c!sk&!so+!sc=^!sc-n!ul0e!t@Fk!s[3f!t~'!s/4!sm,kQ7g!sW+g!sN'!w'5d!sr4!$yJ4!v55]!uP-!$}s,9!$|E&!s/6g!t-3!s/6!s\Ge!s/F!t$5b!s/~!s/P!$yt~!$ytM!$#=18}f!s1'7rf3!$#>+O4!$yU~!$yU+24O2S9i!#W|%!#q2+!#@C%!$x_F!$wSD!$t@r!$s}B!#[~$!$pVE8:Q!$s&$!tnr!#\:Hi!$rT$9k!t|0S9lO!$rW^9!&Qv&S9mQ!$r<$!$nov!w&%!$i}+8?!t6~!uK,!sSBk!$-z/!t`zkQ!$qaR!u5+O7S9n!$nTY8DQ8B!uIE!$o:\!w',8E!t6E!$o>g8L!&n_&!#DV+oO3S9p!vU$!#eqH!#ec$!#M<'!$nqX!s+$_!s+$`!s+$!$nY/!s+$b!s+$c!s+$d!s+$e!s+$f!s+$g!s+$h!s+$!$mpY2TO2O2Q!$m]'8OQ!$lr34Q1;!$l=/8P!$lh$Q!$le,8W!$l^37!$l^&!#hL&R!$l#&8Uf6!s?-!$l6$;!$kr119!$lX$!sM/:!$lA/8Yf:!tA+IQ1Jf9!$l4$!ts$]fEO2Q!$kk,Q8`!xc/q!$kt$!#ip$r!#ip+r!#ip$8`!#Pp/!s+_!$kgv!$kZ'!$kO$!$k7$!$jw$2b!$8:-ZPQ2af2fJ!$jw~!$jw~!$jw&9aQ8iQ47O1S9sO6Q9KQ!#j/,1>Q9^!xM/tQ!#j4&9N!sD'JO2S9u!#j469!#Po0:Q6B!$FC2!#PU$7YQ!#PJD3t!tH%7Y!#PJ~!#PJ~!#PJ1!%?g+Q!%?+~!%?+$88Q3i!%>y4!#DG~!#DG-!%6zD!%4$D!%2eD!%1JD!%0+D!%-uD!%,fD!#<Ba!#;|$!$Gw+!%'EZ!#;R~!#;R?3m!#;C28SQ8TQ8VQ8XQ8ZQ8[Q8\!#9=+9qQ8_O2Q!$}T~!$}Tc!#8kA!$|d/!#8k~!#8k~!#8k39sO6!$HY19t!$HN-!#8H8:!#8H0;Q6A!#7{/!#cp@f1O1!%v@?1J!#c^-!#8W%!&EZ32^!&EZ$79Q7;Q!&%i~!&%it!$@^$v!$Ao%!&%i%9w!#qb>w!#qb>wf!$d7~!$d7W!+//'9x!sVBj!&%i[9=O2S9yQ1IQ9=!&%i~!&%i+!$d6~!$d6~!$d6f!#37&!#o/A9uO1S9z!$d>M6;!$>=3@!$>=0!&qx'!$0F6<O2S9{Q5GQ6=Q6=!$U>$!&$i&6=Q!$'['6=!$0F~!$0Fx!uI$O3S9!$dZ>9!$dZ>9!$dZ]!%&>_;!u6%O2S9}Q6SQ9}!#Ev'!%&I99|!%&I~!%&I~!%&I~!%&I[1k!yU$!$0&%!s1$!$0&/!wb%~Q1I!sN'S:0!$0&%!s<+]O2S:1O2S:2Q6`Q9~Q:0!s+$1Q6aQ9~Q9~!$0&&~!$0&D!{5$!&k'&=!$0&~!$0&~!}V$:2!}H>!sC%!}H:!sC%!$0&^!}NC!$-D[!}Z-!#L2?}!$-A1!~1<!yb/!$,X$!~A0!$,E~!$,E~!$,E~!$,E~!$,E2<O2O1S:3!$,EA>O2!$,B>?O4eg01?oS:4!#=I$O2O6!s$Ag01@PS:5!sn-!'2,%eQ6NO3O4S:6eQ:6g01A]!#>Y&!sH$6?Q!'2a1!'2s'!'3H'!'3e'!'4='!'5,+!s\+!'5j'!'6d'!'7`'!'85'n!s\3!':`&Q5e!#?|&!#yFBS:7f0O4Q!ud0:7O4S:8eQ:8Q4>!wj$xQ6uO1S:9g01C1S::!'BC$1D8S:;Q3D!+I_$:<!'4v&cO1S:=O1S:>g01D[S:?O3O2S:@Q6}p,2FAO1O3!xp&:9Q!sw%Q:;Q!sj%4<O1S:AQ!s]'BQ6}Q4!'5?$:C!s^=13Q1?O1S:DO1S:E!sf+F!tE%nx!sh%G!sh>@O1S:H!s`+I!s`$!+kd$!sb$J!sb=26O1S:K!sb$S:LO2S:M!se&old!se%NQ1SO2S:OO2S:PO2S:QO2p,2H9Q4>Q:CQ:Qp,3H25!s5$GQ:Pp,3H16!s5$JQ:O!sD$4!s5$NQ1S!s5$6Q:?O4!s$'!to-@Q6}Q70!w32!vl$!&IE'43O1S:RO2!sL2F!sL-!'=W$}O1S:SO1S:T!sT4I!sT3!sO%UO1S:V!sT4M!sT1bO1S:W!sL&1SO2!s$'S:XeQ:Xeg01E7Q5;!w6$56g01FES:Y!&06$FeS:ZO2S:[g01H3S:\Q2{Q:ZQ:>Q5`O4Q56Q:[Q!s=,AQ:R!s=6EQ:T!s=6HQ:V!s=6KQ:WO4Q2|Q:[!|w/S:]O3S:^eQ:^Q4>Q2dQ1iQ8b!$nS%!#=>$!'1g311Q1BO1S:_O2S:`O2S:aO2S:b!sU&!&B]'!sB%cO2S:!s?%dQ9RQ48O2S:e!sS'!$o`&!sS%fO2S:!tF%!#>G$o!zB&hO2S:iO2S:jO2S:kO2S:lO2S:m!'`T$!u-$!%Nk~!%Nkii!#@~=1i!#@~=1if!%Ul_f0Q8b!$^6&HFAO3S:!$lu-!#JF~!#JF~!#JF~!#JFN!z9S!yg/!zEN!z9]8b!z9>!sC%!z9:!sC%!z92;!z9$0fO!'2H$:o!z:$q!zR$!&}dk!#HR9!'r1C?!'2X3?O1!#r9'S:pO7S:q!#n@':p!&k{T!+w0$BO2S:rO2S:s!%o+$!,141!%NH4FAO2!}=2!&~eF!z[%!#_H~!#_H~!#_H~!#_H04Q4>Q2gQ:m!s/$!$r}$!#iK~!#iKge!}Q>!sC%!}Q:!sC%!#8dV!#tE8!%Bq8!s+&sf2Q!&=9%!%Bt+:u!%XbC6!$7/Y8AQ7wO7S:v!sgZ!$7pE!&3#%cO2S:w!#Te&7yO7S:x!u,[DQ81O7S:y!$#&+6!#z,lS:z!x&91L!,+W&:!,+g,4O2S:|f5O2S:}Q2dQ:|f7O2S:~!s3&9O2S;!+A`$!sT$!#y&dS;1!#x[,!#xF%!$28'4holdfD!#x13!~z%!%]#~!%]#~!%]#~!%]#~!%]#~!%]#>f!#5H>f!#5H>f!#5H~1Q!#4~D!#?aE!#`c'S;!$1nC!#54D!#48D!#3q,;2!$-xm!#3n8If0Q2OO2Q:}Q:~Q;0Q1If4!,Hc0!#3C[!#3@CC!#3@~!#3@~!#3@~!#3@j!#Av$:bQ:lQ4>Q3uQ:aQ!++I+EQ1FQ:_O2S;3!'X=+:_O!'X=&:`!xr'S;4!s/'5!'X=/:_!'X=3;6!'X=/!sk,!y%$0S;7!#4z~!#4zb:a!#4z=!sC%!#o&:a!#U&[6tQ;4!%tU~!#4|$!'Y931BO1O3S;!$V7'!%thRIQ3z!xP3!+77&!'9w/!#o<4!~-~!~-~!~-~!~-E!s+$!#o<'!~:$dQ:kQ4>Q2hQ:c!#>h~!#>hi!+zDe!|lT!+vw%!z;~!z;~!z;~!z;QS;!'Sz&;3Q;5Q;6Q!#7p~!#7pec!#7p>c!#7p>c!#7p~!#7pfLQ3=Q!#7]_X!#7]:!&+z/!#7]~!#7]~!#7]~!#7]feQ:jQ4>!#pP$!#7]~!#7]h9!+,n>9!+,n>9R!#OG]!|SY!#Zg99VQ4R!$Zh,9X!|EIS;:!#gP'Q9Yf1O2Q9\!|G5S;;f0Q48!%7g$!%PV~!%PV~!%PV~!%PVZ!%\`~!%\`h8!|,>!sC%!|,:!sC%!|,~!|,L4RQ9WO7S;!$b5+9W!#pWT9ZO2S;=Q!%@o$!&?p<LQ43!%Jh$;>!|@~!|@~!|@~!|@c!#9[%gQ:iQ4>Q2`Q:!#pF~!#pFWQ!+w0~!+w0XS;?!#F`~!#F`u!#eN>:!#eN>:f!#F`~!#F`fj!#F`cl!#W?~!#W?~!#W?~!#W?~!#W?-2lQ:h!s/$!#;K$!#W?~!#W?gj!#W?>j!#W?>j!|Y\:zQ!#v[?2nxf?!#vY~!#vY~!#vY~!#vYr!z>/!zb;!zV~!zV?k!zV?k!zV?k!zVM3!,P9&4rQ1^!#vY~!#vY1!#h[/Z!$7<-;@!#vi~!#vi6@!#vi~!#vi'1]!#vi3!-LT/!s+5!#vid2nxf>!#vg~!#vg~!#vg~!#vgp2oQ1S!s/$!}+%!#;:~!#;:gm!#3b>m!#3b>m!#;:{4havef:p!$2o~!$2o~!$2o~!$2o~!$2o>!zF/!zd5!zXwn!zX?n!zX?n!zX>!$K]+0!$2o~!$2oC!#;</f!#;</A!#;<~!#;<6A!#;<~!#;<+~!#;<4~!$3#~!#3P'9!#3PW!$Mw~!$Mw~!$Mw~!$Mw8!$f>-!$fD+!${W&g01HSS;BQ5;Q5_O2S;C!$2|$;CQ2B!%RU&!$|,'!sO&bO2S;D!sO&D!$u;%!sO7cO2S;E!sO&EQ:`!sO;lO2S;F!sO&F!sO>|O2S;!-kc%;G!-82&!sO6}O2S;H!sO&H!sx=:SO2S;I!sO&IQ1]!sO;UO2S;J!sO&!-d6$O2!$g{/!$h%%;KeQ;Keg01I]!$rC%:YQ6kQ2{O2S;LQ:\!s4%Q5_Q2B!$g%$!s=0bQ2O!s=6cQ:`!s=6l!s=9|Q3a!s=6}!sT8:SQ1]!s=6UQ1~!$h[$;LO1S;M!$rG3;NO2S;OeQ;OQ:?Q1SeQ1Seg01JlQ5;Q;MO2S;PeQ;PQ4>g01L;S;Q!$rs-\g01MIS;RQ3PQ5yg01NUS;SO4S;TO4S;UQ2dQ!sY2Q!sT&pQ!,0I%rO3S;VQ!s]%WO4S;X!s]>t!sO&YO4S;Z!sO>s!sO&[O4S;\!sO=61!sO&]O4S;^!sO>8!sO&_O4S;`!uQA~Q!,+v%cO1S;aO3S;b!se&cO4S;d!uY@3QO4S;eO4S;f!u0@!sO%gO4S;h!sO=;b!sO&iO4S;j!u0A!,,s313Q1e!,,D/;kQ5xO3S;l!s~&mO4S;n!$mX$;oO2S;pO2S;qO2S;rO2S;sO2S;tO2S;uO2S;vO2S;w!$mg%!}_$7!zI$xQ!&P,$2OO2S;y!#I^~!#I^h;x!#B+=!sC%!#B+9!sC%!#tM~!#tM3!+eIP!&Op+!#gGN!+eC&Q99!#gG7!$oq~!$oq~!$oq~!$oq~!$oq/!|,~!|,:!+nP>;!+nP>;!+nP~!+nP8!$nf,!%8]@3Q3I!$Vx-z!|0P:sQ!&Xf$!#5;$!,X~6:!+nN~!+nN~!+nN~!+nNY!#G[$!#9[%U!%l_%:!wC&|O2eg01O5S;}Q5;Q5yO2eQ3Pp-0g01P@S;~!#<1&TO3g01P]S<0!#<$+g01QgS<1!sK-S<2O4Q!su%<2O2n!vF'20101eQ;UeQ4>Q;XQ;w!#;E+4:O2S<3!s4$>Q49!'`|$!ts$<4!~F~!~Fj<3!~F>!sC%!~F:!sC%!#^,W;:Q!$7~$;Q49fk!$7~~!$7~~!$7~~!$7~~!$7~~!$7~D<4!z0?4!z0?4!#9P~!#9P7!$7_,!#9P?!'uY$!%K/+!$A;H<5!tg&;!'p-&1!#3E+!$AC5<6!$84+:O2!|K~!|K~!|K~!|Kc!#9h/I!&+f'7H!w\,O2e!#8q%;V!#9h'Q!#9c+WO3Q!#9^-Q!#9Y+WO3S<7!#9Y+7!#9Y5X!#9Y$ZQ;v!&$3/2dQ:{Q!&$3$!#9R$8O2S<!'y@$S!$hV%<8Q!,my~!,myX!~_6!$C_><!$C_><!$C_~!$C_8!$6YK!&FE$x!&F:$<:!#E?0<;!$6jS!z8$3z!&3x$!xa%<!$6uB!#EG~!#EG~!#EG~!#EGMS<=O4!%y^'!~h+!%y^,!~`%S<>!~c'5t!~c7Y!~c=YO3S<?!~c,?!~c6Z!~c%\Q;u!#E>,4O2S<!y/$7!+^b$S<A!~K~!~KM!$EP$!~Q$!~K6!'8_><!'8_><@!#E6d6Q40fm!#E6~!#E6~!#E6~!#E6~!#E6~!z0FA!z0?A!z0?A!z0\<5Q!#B{-4O2!z8~!z8~!z8~!z8c!#B{-8o!#79%l!#Bs15s!#766[!#76<[O3S<B!#76+B!#765\!#76$^Q;t!&mq/!#Bs'9!#w5$S<CO2S<D!v~$!$4b$hQ<CQ;!,G>~!,G>i<C!|D?C!|D?C!#Bs~!#BsfL!#Bs%E!#Bs1F!#BsYX!#Bs-G!$rLB!#Bs~!#Bs~!#Bs~!#BsOHO4!&O8'!~`+!&O$,!#Bs&I!~c'61!~c7]!~c=]O3S<J!~c,J!~c6^!~c%`Q;s!&>C/!~c,_!y$&KO!&O<'>Q9RQ<K!$t:~!$t:~!$t:~!#C,-8Q2afl!#a=~!#a=~!#a=~!#a=~!#a=~!#a=EK!#9g>K!#9g>Kf!#a=~!#a=^!&RR$!#a=Q!#a:1Q9[!&]C+!#a@9f0Q!$r@$l!#E8~!#E8~!#E8~!#E8]!&D&&!#9^+u!#9^%t!#E@168!#9[6_!#9[<_O3S<L!#9[+L!#9[5`!#9[$dQ;r!'qv/!#9['1>Q2^Q;aO2S<M!#9f%NO2S<O!#9i+2`Q<NQ!$q,'!~b~!~bdN!~b?N!~b?N!#EK~!#EKfj!&DG%!wr%PO3S<Q!#EV1R!#EVYl!s{$!xl&S!#aK~!#aK~!#aK~!#aKoTO4!}-&1JO2S<UQ8i!/W^$<V!#31-1>Q9C!sJ&W!#mS'9C!wt,O2S<X!#mV'b!#3G6c!#3G<cO3S<Y!#3G+Y!#3G5d!#3G$fQ;q!#mV2<9!|M$WQ!/p&%1RDS<Z!t8'6}f0O1g01SDS<[g01SdS<\Q2T!uG$O1S<]O4Q3QO3O2S<^!#Fa-!&-=$!#nO$_!t2/Q!t,/!+]>$<`!&<p$3QO3S<aO2!#4S~!#4Si!-1S><!-1S><_!#GA[!#4PW!-1FG<;!'tQO{Q<<!#?h0!'tI0!#Hv~!#Hv~!#Hv~!#HvO>Q2WQ<a!$iO~!$iOiW!{n>!sC%!{n:!sC%!{nY!{k2!+]PSIQ3!'6l+!{Z9!tn$!s1$!#;w~!#;w~!#;w~!#;wUbg01TAS<c!#8L&3tQ5GQ50Q<=Q6Zg01UVS<d!-XC+!0:y&!#Ld$!'m|$<eQ6b!$Ww%<dQ6UQ1Lg01V0S<f!s`+!sX+!,[7$!''i'<g!-E_,!#9Y~!#9Yi!&,s><!&,s><e!|i~!|i>9o!|iI<e!|i'S<h!y<-!|l~!|l~!|l~!|lKO4S<iQ:9!#EM%3tg01VRS<jQ6uf0O2S<k!$cs$<kQ!+x~$6VO2S<lO2O2p,2WSf1g01W<S<m!sj+Q!se%!|H$nO2S<o!sh$nQ<lO2S<p!$e1$!s<+7Y!#FI$qQ6`Q<oQ<p!sB,!,YL%!-PE,TO1S<rO2S<sO2Q6cQ<oO1!&dl@<nQ<n!~3&!t_%tQ<lQ<s!-S<81>!-S<D!sJ$!s%$!-S<31!ys&!-S<2S<u!-V[%6eQ6VQ<rQ6mOBO<O6f0O4Q<q!#=K~!#=Kid!&|z&!xQ%LO2S<v!y8&v!&}%&<!&}%>!si3QO2S<x!si&x!si+!$U%>!si3!zP$z!si&z!si+{!#GU_!#GX4!+1LD!&:3WxQ!,AhM8Q3=Q<:!#aG&!'pPa?!tIT!'#W,S<|!$z/H!vm'!~|$6Tf1!wp$f1Q1>Q6!-a>%<}O!'H`'f1f2!sI%2Q7A!x:%~!$yj4f0!xm&bO2S=0p,1Sf`O3S=!tW%!#Jn~!#Jn~!#Jn~!#JnSi2j3Hx!tk%jO2i2k2H!-e/$k!#5_$O8O4!$:C0<>Q!#Tb;8mO1S=2Q!#US,O2e!#WG05tO4!#Wn4e!#Wn<eO3S=3!#Wn'=3!#Wn5f!#Wn$hQ;p!$&Q2<DQ!#V~32hQ<CO2S=4!uB=1DO1S=5!#V~,=6!#V~~!#V~j=!$RN>=!$RN>=4!#V~~!#V~WMQ<F!,w{Q<G!#V~2!,ws-!#V~~!#V~~!#V~~!#V~T=6Q<bQ!#No+1DQ5GQ;9Q<HQ!#EE-1DQ!#E601D!#E6$=7!#E6&Zf1Q!#E1'1D!#CF$=8!#DM%=7O2S=9!#90$!s<+9DO2O2S=:Q6`Q=8Q=9!sB,!t3%<rO2S=;!#Do$=8!#DoH<tQ=7Q=;!#Dd_<u!-,'%7T!#D36=:!#D3~!#D3m!vd$!#D$+!0v|6:D!$}~'=<O2S==O2O2!#DIB!t#$!#D>+!s[,!#D;>!s[$!#D0+!s[,!#D,~!#D,hL!#Bb/S=>!#D0GE!#D0K!swI!+sB1=<O2!%@?'!+N?Q!wW%7P!#Cn/7!0k0%=?!#Cn+Q3X!#Co+1>f1!tE%!+ND9Q=!+NG$f`!$$2~!$$2~!$$2~!$$2Z!s+$j!#A5%!#CZ0!$;&,<IQ!#A>;9MO1S=@!#CZ?61!#CZ6g!#CZ<gO3S=A!#CZ+A!#CZ5h!#CZ$jQ;o!$$k2<O!~u'J!#{w$=B!u16f0O1Q<[Q<\Q;a!#tF&=C!u=-!v-$!#DC'`Q<NO2S=DQ2dQ!sx8!#wm$=EQ5!sl'S=F!#DC~!#DCkD!#DC>D!#DC>D!#DC~!#DCWkQ<R!+inQ<S!#tC~!#tC$!#bB~!#bB~!#bBcQ4>Q=BQ=F!{n~!{nkB!{n?B!{n?Bf!#tC~!#tCA<P!#jXB=B!'OJ~!'OJ~!'OJ~!'OJ[!#LJ+2^Q5CQ;?Q<TQ6ZQ!#t6-C!#t60!#:$$G!#t64Q!#t15<g!s}$a!#h/%!sb%H!#t+~!#t+j=G!|R?G!|R?Gf!#t+~!#t+A!|RFG!#t+'=I!x}-!#t+~!#t+~!#t+~!#t+I!#Ub+2^!#Ub12^Q6UQ5CO1S=JO2S=KO!#sz+!#Uj+2^!#Uj%L!#Uj&KO2S=M!#Uj%!s<'<M!#Uj$NQ6`Q=LQ=M!sB,!t;%!#TV,;aO1S=OO2S=P!#Uz%L!#UzLKQ=P!#Uzb!,0U$9AQ=JQ=OQ6jQ!/G3Kl!#3?%=HO<!#VX-!/z<~!/z<i!#s??!#rq?!#rK~!#rKnj!#rKTQ!#UA4!#q0W9=!#T@/9=!#9K%QO2O2Q!#pp6Q!#pY~!#pY~!#pY~!#pYZ!s+$!#Sp8<UQ!$I1&<XQ!#Pk;<WO1S=RQ!#QY/!#Sp1;b!#Sp6i!#Sp<iO3S=S!#Sp+S!#Sp5j!#Sp$n!&%0&!#Sa&!'ri&;kO2S=TO2S=UQ;yO2S=V!sL&!%`/$2S=!#V:7=TO1S=X!#pR-Y!#S5~!#S5k!,}@>=!,}@>=V!#S5~!#S55!#4S9AQ:pO!+pNf!#ao1!xy%ZO3S=[!#cY'\Q;z!+p=K3UQ:r!#aY'!+p#&!s~%]O2S=^Q;{!#T\0f0!'GE-!s{%!#r,~!#r,~!#r,~!#r,W=WQ=Y!}I~!}Ik!$J,>=!$J,>=!$J,~!$J,==ZQ3IQ92!#K<CW!#Th~!#Th~!#Th~!#The=TQ5G!{@~!{@k!,+;>=!,+;>=Uf!$hd~!$hd6!%r8,=\!%qfR=^!%q^~!%q^~!%q^~!%q^~!%q^~!%q^W!$hs$=!$=l%=!%-B%=!0de>=!0de>=`!{i~!{i9!%qtJ!#Ap$=[!%7t$=a!$}A\!%r#$1>Q=]!%7q+!%r+~!%r+~!%r+~!%r+m!$46/=T!#]R1=T!$46%b!#]J&F!#]J-=T!#]J%c!#]J&bO2S=d!#]J%!s<+_!#]J$eQ6`Q=cQ=!sB-!t3%!$46$f!#]:%c!#]:LbQ=f!#]:b=T!}_$p!{,$TO2!$4>7e!$4>~!$4>n=T!$4>-8y!$3rG=T!$3r-!s[,j!$3r>=T!$3r-!s[,!#]T~!#]Tg=[!$3r1g!#]WF=a!$3rL!swH9!$3__1>f0!#P]%h!#^O/=h!#9k%i!$3i,=]!$3i+97!$3b@FA!$3b~!$3b~!$3b~!$3bw2!&G@,!+;Y$!x@%jO2Q;|!#6E%!#\a8jO1S=k!$1n%5x!s_$O1!#_8=l!#_86m!#_8<mO3S=l!#_8+l!#_85ne!&M&5!s$%g01Wc!t#-!&I/$!t&$O2S=mQ;TQ56Q=mQ;W!s/'Y!s/'[!s/']!s/'_!s/'c!s/'e!s/'g!s/'i!s/'mQ2|Q=m!+;`:S=nO4S=oeQ=oQ52Q:Y!s%$ZQ2{O2S=pQ6!wK$qQ=qQ:YQ!s7$p-0f0!sM+p-0f1g01Y2S=rp,3RNGQ:\Q:9Q6kQ!/Yv,f1O2f0O2O1f!0:&%l1si2m1k!z}$12Y!#>`$12l12m!s:&?!s:'Y12[!yE$?S=sQ:\!tX%!t7$ZQ2{Q5`Q5aO4Q5GO4S=t!ut$q!sN7gQ43O4!+Xa+S=u!sS=`Q5k!s{+v!sN=dQ1J!sN+w!sN=q!tK4x!tK@{!s{+y!sN=m!tK/z!sv?65!sN+{!sN<66!sv&!ts,|!s{@<!s{+}!sN=~!s{&CO4S=~!sv?;!w8+>0!zz$qO1S>1O3S>2O3S>3O3S>4O3S>5O3S>6O3S>7O3S>8O3S>9O3S>:O3S>;O3S><g01Z=S>=!zW%!#iR$4=Q!0O=$6Vp,3Fp!0A1&6VO2S>>!#@N5!#@<]!$w1xfA!+0?$>?Q2PfE!s3&@Q2CQ4!+0e+Q:oQ1^Q<hi2n!1xx&!#<@$ni2o!s8%49!#7q$oi2p!s8'!#7e$pi2q!s8'!0d`$qi2r!s8'!sn%r!#;'=!#Jf~!#Jf/i2s!td&8!#:G$si2t!tv'!sJ%!#M<$ri2u!s>'!#?:$ui2v!s8'!#=}$v!u`'w!s>'!#>7$w!v2'x!s>'!#;7$x!v\'y!s>'!tR%yi2z!w:'!tR%z!s+$nS>A!yx~!yx$2d!-TW$FAQ6P!$3w%>Q6!$N-$Q8fO2O2S>!$:v>>!$:v>>!$:v+!z>$Q!z7;!#SrA!$n][!-El2aO!~x$C!#|qG!sc%>CQ3iO3Q3IQ90!#FK,!#o4E1Lf0!#EI$5aO2S>D!w$+>!-%4$Q95O!+of/2FA!+og/!#^=$o!yh%!z-%!s+$r!#Da~!#DaO!%gD$!|D&!s+$!'BT$v!t|-w!u6-x!uH-y!s+$!{T&O:Q!#>T4!0A/%O2S>EeQ!s&'52Q=qQ=sQ=uQ>;Q!#7Z&Q1>Q1!1Ln%>!+JV$8O1S>GQ4:!$;i'6U!#:N'1S>Hp,4FpSs!#7~%>HO2S>I!#Qf/!}86!#QNb!#^88!$=R%!%2W+>J!}-?J!}-?J!}-CfPQ2sO1Q1^Q4N!$;Ji9o!#o4B>J!#o4&i2{!#5J&!#9$${i2|!s8'!sU%|S>K!yC-!{eK!#]'~!#]'4!{el!s+$|i2}!u{'!#9[$}!s+${S>Lg01[NS>!,&&%NO2S>Ng01[oS>OQ!,z_%NQ1JO3S>PO1S>Q!s<%!sV%>Q!1Q{$1{O2!2N2&!sk%RO2O3!#R6$S>Sg01\HS>T!sG-UQ1!$X`,>R!#Wc$>R!sE$!#Rq&S>Vg01\oS>W!sa-XQ1I!td&2S>Y!sl$!s7$!sl%L!sl$J!sl/Zg01]VS>[!sl-\Q>P!uX'{!uX$!sT']g01^<S>^!sT-_!sT,>Rp,1S!sU,`Q1{!s>%!s+$MQ!1p~%Q!vJ'!s7$!vI'49!vI$!sK'S>a!vH,Q>T!sc+!v<0a!v<&a!v<0Q>W!t:,!u}/a!u}&a!u}0Q>[!sU,!uC'49!uq-Q>^!sH5>aQ3t!sH+49!s:&!ua$!,F`%TO2S>bQ!yH+!%Rq$3S>cO1!yE'2ZP!u{&2T!2Px'!s`%dO2Q2X!yG/eQ>T!sH/!-~^&!s4%!#58$YQ1IQ!%6<$!xX-hQ>W!s`/i!sL$!%TQ$!v@&2T!t<$Q1LQ2X!y?2jQ>[!se/kQ>c!u~'d!y;0lQ>^!sP/m!sP,2X!s?$!sR,nQ>d!s?%!vU'!2WB&>o!vT-G!vT&p!vT,!|s+2GQ!2^%%!s^%qO2Q2I!vR/rQ!|n&!sG%s!vQ'!s4$t!vQ$J!uu$I!s:$!uj,uQ!|l&!sQ%!,3R$G!vP0G!t:$!vP$I!vP2wQ!|d&!sd%xQ>p!vO'q!vO0yQ!|_&!sO%z!sO,2I!|_1!sa$!s>$!y|+!2cS&>|!vN,1g!vN&}!y|-FA!|y'g!y|%!s`+~O2Q1l!vP-?0!y|%!sH'?1!vQ&!s4%!us%m!s:$l!s:$!uk+?3!y|%!s`+4!sL$g!vR/1g!t<$!}x$l!vR1?5!y|%!se+6Q>}!vS'~!vS/?7!y|%!sP+8!sP,1l!#C_$!sR+9Q>~!s?%!v%%!$uy8>fO!#@Z$?:Q1>f!03U%?;O2S?<!#Dv%?;!#@B$?=!s4$:Q>!yG$O2S?>!#i6C1>fT!s{&?Q1>fM!s3&@O2S?A!t0'@!t0&B!s4$?!t0-C!#icC1>fY!s{&DQ1>f!/F]$S?EO2S?F!t0'E!t0&G!s4$D!t0-H!#Q|'!0%>$qQ!2Yu%!xR$Q?2eO1S?I!#6~'f?!#f,$?!sH&S?JfL!s`0!|_%Q>t!s`$K!s`,!''X$fG!sH&S?LfT!s`1!,[I$>g!s`$M!s`,O!s`%O!sH&S?Nf\!t|1N!s`$1OeS?OO1S?P!sc,W!sc%W!sK&S?QfdQ!sL%R!sL,!+;7$f_!sL+S!#Em0!#F,-!#EmF!#Eg+!'6P'!':;9!s%756!/w>$^bS?T!,uM$g01_NS?U!s1%`7!s-&X!#FI&?V!/rV&NO2S?WO3S?X!,v0&!s?%LO2S?Y!,xB+!ss$Q!s_,AO2O3S?Z!#bl$!,vx'g01a6S?!s1'!#l]$TO2S?\Q7nO3S?!/xk1OO2S?^!,yR2!t<,bO3!sW1BO2S?_Q!t1$Q?\!/w#$?`O3S?a!#dK&Q7`!w_%!,u-&!v7'Q!u],!/w;,!u<4Q!tt+!ti+?W!ti3?YO3Q!tB6!,zX&!s/,b!s/4!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ'!#V%%O3!s$~!s$~!s$kS?d!#X|'!+i-/!0#V/4!/,7%:O2S?eO4f2!/,N/9O2S?ff6!-,6-f!sv1!sO%8O2S?gf5!s5&;O2S?hO4f3!s7&7O2O4O4S?i!$+'C!s=8g01bHS?j!#e@U!,xu$gO2S?kQ6SQ3<!#dU&6!$:kH7z!s]$J!vV$gQ2{Q?k!+jH%:DO2O3Q:w!%8_+8S?l!s~,!uZOQ!uU]2GO2S?m!uUX9i!uU4m!+lw&@!uU$7u!uU0!-#nZ!$YhF!tE$3pO2S?o!#i|G?oQ3=!0,,+O7S?p!wE~!wE34Y!w:2S?!$AYO9iQ3wO3!wH34YQ88O3Q?oO3S?r!$Ao,!w@~2{Q:=O2S?s!w@Is!w@4t!w@[q!zi[4YQ3?O3Q?sO3S?u!vGL!-6VQBQ!0/|>80Q8EO!-7ttG!yXG!}`&5O2S?v!-n}$?wQ!-8#/?xO!y1Y!-8#$?!&;M'?y!/yl:@O6S?z!uzu!t=:AO6S?{Q!-:P>9m!sc;BO6S?|O!-7Ly!wC%!-7LO!w#+O7S?}!tc}!-:kO!tc0~!tcC!-9SE!u~@u!#6E/S@0!su`:w!su21!su,!{mV8LQ!-$e-4eO3S@!$cb&S@!09BG@2Q9oO3S@4!sr-!-9{&>G!%Pa1!s$5S@5!'hwZi2~4__x!0$Q$~i304__x6pB0130i314__x7!s4$1i324__x8!s4$2i334__x9!s4$3i345__x!0$Q$34i35!s5$1!s5$!t&%!,}~B!#ZkU>}g01blS@6!#b|%@7!#c=$f3!#ev'f;O2f4!#eg,@8Q>pQ!sY,9!sY&6!#iz'f!/~~%!sY,:!#]e+!2e4$f:!#]e&@;Q>P!su-<!#dg&>f8Q3sO2!#qK'f5O2f<O2S@=!#oO'!s}+;!s}%;!#_W&!sn'f:!sf,6O2S@>f=!#r%,!-<L$!#cv%f8!0'E88O2f!'gt$!sU%D!sU&=!-=K2!sU%=O2S@?fE!sX-G!sX&<!0'<8<O2fH!sU'!sP%?!-=C$;!#hj%>f;!tj$f?!sM1@!/e,$@@f>!sP+>!-=W$@!sw49O2S@Af=!sP+=!sz/!vM%AQ1J!,[Z&f@!s3%!#fN'>!#fA$@B!sw%!s3%!%?R&>Q@C!&ZN,1>Q@B!#fM'!w5%!s+YS@D!sG>!$Mc'!s+$!'r$-~pB113!sJ$31!s+$2!s+$3!s+$!s\$35!$]w$!s+$!-+t;f0!-+S4fRfYfffm!%[`$Xp,1SfQ!$O1$gfnfWf^f>flf=fsf}f~p+01@!-+h53HSap,4HFAaOOS@!$MS$!$1t$!$#CjBi362H!sz$36i373H!36[$37i383H!35x$38i393H!#5B$39i3:3H34pB013:i3;3H33!s3$;!$25Bi3<3H32!sS$<i3=3H3!#4r$=!s`E>3H3!#5V$>i3?3H2!#5r$?!s`E@2r3!u0$@i3A2q!s2%Ai3B3H!$PQ$3Bi3C3H!$PL$3Ci3D3H2!sM%D!ui'E3H!#8@$3Ei3F2r!v&%Fi3G2q!s2%Gi3H3H!38x$3Hi3I3H!3>M$3Ii3J3H!39R$3Jp!vp&K3H!3:7$3Ki3L2r!t+%Li3M2q!s2%Mi3N3H!3>n$3Ni3O3H!3;%$3Oi3P3H!3>v$3P!s+$7i3Q3H!3;s$3Qi3R2r!s2%Ri3S2q!s2%Si3T2H!tW%Ti3U2H!uj%Ui3V2H6!s2$V!s+$!$B]$=i3W1!yv$3Wi3X1!yo$3X!sB$>!s+$@!s+$A!s+$!&YE$C!$6m8!1$u,O2S@FeQ!s&'!$6r+vQ>:Q!$GN3!1#N$!$GN'>>Q!$@L~!$@L37N!#4q'7N!$@L/@!%Jp>@!%Jp>@G!$@L~!$@LE!'i2'!#S/G4!$@6fkO2S@H!#8]+H!$@6~!$@6~!$@6~!$@65V!$@6&@IeQ!s&'!|B,wQ>9!&]Z/!$XO6f0O!$@}&!uO$SS@J!|w-!1Y}&!|v-S!|v~!|v17DQ!/nB%!&:~$@!&uH>@!&uH>@K!|d~Q!1<[B!'KS$!-9pR7GQ1LQ<}!-9fB!{m~!{m~!{m[!&6v&!{25=2!{u+LeQ!s&'!{u,xQ>8!$I,/2\Q43O2Q11Q16O1S@MQ4!$\G'Q!$Hu%ZsQ!$HjD!$s4b!{d5!$HUffB!$H=$2PfF!s0&CfI!s0&;fL!s0&0Q!$Fq%y!wC-w!wm'!$Fq~!$Fq~!$Fq@!s+$!$Fe%!$@7'!$Bt/!$?y-1NQ2\O2!3j`'1NO2S@N!$Bx/!si-!$Bz-@!s7$IQ@N!$Bz2!tB/!$B|,!sW%L!sW$!$B|0!sW/!$B\&2\!$B~0!sJ7@N!$?V/Q2\!s<%Q!$Ee$!35l%!$Ee+1D!um,40!um$!sK'S@O!$Ee0!sc'!ui0!$4J$Q@O!ui3!t:,!ug/O!ug&O!ug3!sU,!$Ee'0!ue1!sH5@OQ1D!#TT+0!s:&2{Q>bQ>eQ>fQ>hQ>iQ>jQ>kQ>lQ>mQ!$B`2oQ>rQ>sQ>uQ>vQ>wQ>xQ>yQ>zQ!$?c2|Q?0Q?1Q?3Q?4Q?5Q?6Q?7Q?8Q!$<^E!$<?$!$<4'@M!#RQ$!$<1@!$;j$!$;_'!s[/!$;\<!$;=$!$;2'!s[/!sI$?IQ?JQ?KQ?LQ?MQ?NQ?PQ?QQ?RQ!$8D~!$8DD!s%%!$#'%T!$4J3^O3S@P!$59&!$6r'b!sI-_O3S@Q!#|k$!$5P5!$6m%PO2S@R!$5d3!$8\1MO2S@S!$7Q2CO2Q?`O3S@T!#}|&!$5|&@U!u23!t|+@S!t3'YQ!tn>!tc,Y!tc4]O3Q!tB6V!tB&!s/,U!s/4!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ'!$7@~!$7@~!$7@q!$7==?g!$78'<O2!$75,?e!$7'??f!$6y'=!s^$3!s?'hf7!s^/O!/=uC!$4lD!$2_E!$0ol3i!$5'W?v!$,@23i!/?`&5O2O3!$&V&dO2S@W!$56,!utDp!$/K~!#^n'?vQ3K!$2w$!$2^M!$18~!vv-!$0w|G!$0wB!$,{v?{Q!$01>?yQ!$,E`!$/AOCO6!$/>YDO6!ttG!$,xD!$+]~!y\$@W!~30!srC!$+|D!$+OD!$'lB!$'^7@M!$'^C!s$/!$'_R!s+$~pB01!#tD%!#tw$!#u2$!#ue$!#ux$5i3Y5__x1!sA%Yi3Z!s5$!sJ%!&|2$!$'Cu!s%%!$'86=!$'80Q!$'%6=!$'%0Q>c!$&b'!sS&9!sS'T!sS$:!sS-!$&T'<O2Q1If<!$&T2!$$?$1C!#~F%>f>!sd7=!sd%=!$':3=!$':+7!$$-%!$'70DQ1LQ8Y!$&#39!1+<$!$&V3>!$'08>!$&V-2dfJ!sU&=!$',2@?fKO!$&,+@@!up%!$'Z%4=!$&M4A!$'F$?!#Xc%AfAO!$'?29!/BZ$!tq+!sm-!u}%D!$&j-C!s3/B!$&w1@!$&j%X!tI%!s3%Y!#q@+Y!$&w1X!#V:'!vu%!s+~!$'$g3Y!s+$Zp!$'4^`fffmf_!$'8=e!$':HZa!$'@0SpB!$'=tp!#}:'3!$'%%!s+$!$%J$:p!$&lG!sL$<p!$&^G!sL$>p!$&PG!tX$@!s+$A!s+$!t|%C!s+$!$&/%!s+$E!s+$F!s+$G!s+$H!s+$I!s+$!$%_%!s+$K!s+$L!s+$M!s+$N!s+$O!s+$!$%7%!s+$Q!s+$R!s+$!w@$!#7{$3U!s+$!$$j/!s2$W!s+$!$$`V!0e:-O2S@ZeQ!s&'!#nM+yQ>7!$$`4!0U]$!$$`~!$$`?9!$8F'Q9;!$$`0[!#vz>[!#vz>[f!%B-~!%B-T{O2O3S@\!$$vM@\!$$vf{O2S@]!#6\+]!$$v~!$$v~!$$v~!$$v4!0I,%O2S@^eQ!s&'!|X,zQ>6!'-b+!$$M/2!1:o&!|d-Z!|d~!|d18tQ!+3b$!0y8%@!']_>@!']_>@_!|R~Q!0xQB!+1-$!0xQR8wQ1LQ=?!0xGC!{F~!{F~!{F[!&sk&!$$O5@!{N+`eQ!s&'!{N,{Q>5!#9$5O!#9$~!#9$DO!#9$+O!#9$0!->1>@!->1>@a!#9$~!#9$T65!#9$$b!#9$Nb!#9$e65O2S@c!#9$+c!#9$~!#9$~!#9$~!#9$5]!|X+deQ!s&'!|X,|Q>!0Ku0!$:x<!#CN+!uT$S!$2`+>FQ>GQ47!$2P2SsQ>IQ>LQ>NQ>SQ>UQ>VQ>XQ>ZQ>\Q>]Q>_Q!%IL4!4o/%!$&e+2^!$,T,a!$&e$!4oT&@e!$&e0!sc'!$&e/e!$&e%e!$&e3!t:+!$&e-e!#Q$%e!$&e3!sU+!$,L'a!$&e1!sH4@eQ2^!#Tg+a!s:'!$&e~!$&eW!%?X?!%>k?!%=~+!$%u~!$%u`!$~k,!$}9D!#m9f!#je~:Q2{Q9j!#jZ:!$dx\!s+$!#`?G!sP$!#_yu@8Q@:Q@;!#^F/!1+-%!$bS,!$\~~!$\~FQ!$[oxpB!#WX~!#WX~!#WX~!#WX}!+;j&!#<#5z!#W`0feQ!s&'!#<++}Q>3!#E^5{!#E^~!#E^D{!#E^+{!#E^0!4l$>@!4l$>@g!#E^~!#E^U<!#E^$h!#E^Nh!#E^f<O2S@i!#E^+i!#E^~!#E^~!#E^~!#E^4!/Ku%O2S@jeQ!s&'!|X,~Q>2!'Bh/!#E^<C!#EY5!$YU&!'0_$=J!$YU%!&Ev%JO2!}6~!}6$!'-wg!|iA!',M%!y`W!$Pp~!$Pp}!#63~!#63%9vQ1LQ<M!$^W'!-&,>@!-&,>@k!#5y~!/qIB!+H_$!$^WR9yQ1LQ=Q!$^W~!$^W~!$^Wx!&}%&!#]-5R!#4,%S@leQ!s&'!#4t'>0Q>1!#>N4!&h:$!#>N~!#>N?=T!#:L$=_!#>F'!,}n>@!,}n>@m!#>F~!#>FE!&yP'!sSA!&_8$!#=}W=h!vM&i!#=k~!#=k~!#=k~!#=k/=k!#=k'neQ!s&':4!{u%!/b-<g01cIS@o!sv&!&LW$=qQ=tQ><O3S@pO3S@qeQ@qQ2pQ2~!&Cb$@rQ@p!$'a$@rg01dUQ55g01ebS@sQ5?!s%`:UO1S@tO1!s$IS@uQ3QQ56Q3P!s/92|Q3P!$IC&S@vQ56Q6zQ:ZO1g01gCS@wQ5dO1!s>-Q@w!3#+'1S@x!sA3m!sT2!sG4~!su466!sZB6>O1Q2|!s9'!$KD4S@yg01hN!,jo6!4W8-3!s+03r!vJ/z!va9{Q:]Q;Ng01i`Q2{Q57O2Q=nO5S@|O7S@}Q!xx%~dQ@~g01j@p,2fxQ55Q@sQ@uQ@vQ@y!sk%Q=n!/^A$7Q58Q59Q5:Q@{Q6}Q@{O1SA0p!3Su$kQSA1g01lk!3sc&!u55!s8'!u-:A2O1SA3Q56Q:ZQ5>!'Np%!s4+!&9V&!s9-A!s40B!s40C!s4,!3|A&!sB+E!s40F!s40G!s4,`!s/'~!sp-1!wo43Q!3xQ$!uB/4O1SA5!s]&:V!s/'T!ta7g01n:SA6Q1gg01oHSA7QA7g020VSA8Q:W!tC$AO1SA9O2QA8g021dSA:Q:W!w41!s%4!5$&6SA;O1SA<O2!%wd&A7QA:Q5fQ:!16~$Q!sC$5fQ!tb$Q:WO2QA9O!,{N&A=!u<'m!uW35>Q5Q!vm0R!s40S!s4+:R!s=-U!wr>W!s40X!s40Y!s40Z!s40[!s40\!s40]!s40^!}a%!}^$3!s$aSA>Q56g0232SA?g024>SA@!&S]$Q5G!/fn'A?QA@!,xW%5CQA5!s=0m!s=$GQA=!s=0d!s=/2|QA?!u#,SAAQ@tQ!,~S2_!y3?!s%~!s%:!4dnJSAB!sIEC!s?;DO1O!-&Z6!v%5ADO1SAE!s_'F!s,%G!sd6cQ11QACO1SAH!sE6lQ!s=8|!s\$E!t^8}!sY8:S!sY$F!sY7:U!sB$B!su8@Q!u-8!#s@%!sB8A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=%!-3]4!s$c!t8$RQ5y!s/&;V!s8't!s/'s!s/&61!s/'8!sS'b!sS3!sJ+!sA+;lQ2|Q;R!#7A-I!tR5!&n>$;RO2SAJQ!-02$!t9&t!v-%!s=261!s=55y!s=;!sk75s!s=%2|QAJ!#;1-QAI!ta&=qQ:ZO2SAKQ:\!s4%Q=}Q6>!st&!s=/|!49@+!sB4{Q66!s=6yQ5~!s=6x!sp>vQ5m!s=6u!sY>tQ5d!u]&K!#=h59SALQ:7!#M;%2pQ:Yg025JSAMQ2~!0-C$2SANQ:\Q!s9,Q!s[$O4SAO!#MA$ANg026Y!#G[+3Q!#G^%@|Q!0/3&8QAOO3dQ3R!t7$9QA0O2f6f5f4f3f2Q6QQ@rQ@p!s+$!#Nv+f0O3i3[1lpB013[f1Q@}f0O6ONQ6wg027`Q:<Q:9O2SAPQAPQ2dg028LSAQQ5;g029WQALO1SARf0!$ST$6xQ:<O1SASQ!+x'%2:aSATf0g02;ng02=<Q:]g02>JO2QARO2O2Q;SO3SAUQ!0,T&f2f1O2!0,]%f!vF$VO3SAW!#xs+3W!t\%?S!&vo,ALO4SAXg02@]SAY!s@$3RNGg02AkSAZp,2fxp,1RQ!#Jo$QA1O5SA[Q!sA&f0!0'E'g02C2!uT$O2O1SA\g02D:SA]!0'3$Mg02EG!sF%3SA^!sp$O4!#F8&_i3\1R!vu$\SA`O2Q6wQAPQA`!s/'PQ2dQ!tq-Q!tT3!#Km$ag02FPSAbQ!s%'!u-$<`g02GXSAcQ5Gg02HUSAd!00]+2SAeO3Q=5Q!s-%EQAcQ5CQA4O2SAfO3Q=X!s9$G!5wH&AgO3SAh!u=&Q!02$,f0Q:LO2Q6}!{o%3!sC3!02C'4O1SAi!02C$Aj!sYG5wO1SAk!sY&l!sY$!03Z,Q!y\'QATf0!}7$SQAj!s/&!sl+3pO1SAm!sl$!sB325O1SAn!sB5@M!sV81XO1SAo!sB52G!s:/Al!sC'L!~_$SO1SAp!~b4!{@'qQ!zy0X!#LQ&i3]2R'!y=$]SArO2SAsf0!y6$_!y6$Q!{<$Rf!vb&ASQ!|4/3!|4$AV!$&6&!{~+QAX!yr;1QA\Q!zn0Q!tB%!t9'3!t986!t9V4!t95!t#57!t#V5!t#2!u8&!t#19!t#V8!t#3!sT@9!sT0!tS&!sT<<!sT2!sL9=QAaQ!~L36}Q8hO1!}h%Q1kg02J3SAtQAtQ4l!4ZS&!06-$A9O2SAuO2Q4lg02JPSAv!sH'A;O2!60+&TO2SAw!xn%tQAvQ1z!sM+wO2!sR&zQ1k!t-+~O2QAu!zx%!6&`$AxO2SAyO3Q6}Q9KO1SAzQ!s6'<UO1SA{Q!#3v'gO3SA|!uw&SA}!'?:'!v&<!0;R'A3O2O1Q!#6|'QAAO3!viB>!vi$!t>'!xs%ef0O1QA}!5V\%8hQ2{!sf;?!wQ9!sh%yO3Q!ub'!uZ2!t?+012Sf0Q3t!%N#$!tu@!#8-3!t%$SA~!t4B!u?&9K!u?>@!t01~!u;1!u3A1D!$Nc$!vBI~Q=5!u/%B0!u#A<U!u#>A!s|,B0!t|+!tt>2^!#rQ$!uwEB0Q=E!zQ1B1!su&g02JnSB2Q6x!0M`$xf1O1!#:Z%6xf2O1f1f0!0N/'<jf3f2O2!s/%1O2O3SB!$:A&!sI+!#@Y$!s/$0!%&x$!ss$3O1!sA$!sV&SB4QB!sB'4O1!t$$!sB&g02KLf2!tJ%f0!#}U/!s-%0i3^2b!$=>$^i3_2b!$=P$!$=t$[SB5Q!uM4B!$;6$^!s+$!$;r$[SB6f0Q6uQ:;Q6uQ@{!#=0$B7QA0!$&l%@{!3hp'<jQ6uQB7!uU$Q6uQA!uW$d!4jV%CSB8!#75&!su,g02L0SB9!s7%O2dO3QA0O3SB:Q6Q!#F:$!s+$!x9/!x6%p,1Rf!#C>,B;!xP+CQAaQ!x7+i3`1b!uw$`f1QB7f0!y23!sw,QB7!sx-<!sx+B!sx0QB5Q!v:1A2!v:&=QA!+6h&A2!v:3=!v:,a!v:2>!v:0!su$Q!v5%A2!v5&aO3SB?!v5'a!v53!t|-Ef0!t{,!up,=!up4!sZ-DQB=!uX-!}N%Ax!}N3!sX-FQB=!#4Y7cQ5Gf0O2SB@!#EM$!s-%E!}k@!#F/,g02LS!#F=+!u%<E!tO$h!}f,MmQAPQArfFQ4>!~];F!~]$!#FZ7F!#FZ1SBA!sF2!#FG0SBB!sF3!#F43SBCQASQAq!sM,H!#?r6XSBDO2SBEO2SBFO2QB8QB:Q3}Q:9QB7!x\4!{T,H!uG0!x]%QB>QB?!sd'=!yB>If0!sc3f2QAaf0O!$Az$CQA0!s3-4>QBAQBFg02NGSBG!vY,;Q:<Q:K!zx&!s2$!zx$SBHQASeSBIO2SBJ!#Mj-NeSBKQA>QBIO2O2O1!vz'fBQBIO1!#Qv%!w7'2SBLO6!vg&!sp%!#Jp%!{{%!s6&Q:9!sJ%!#MQ$!sI%!uQ%SBMQBLQ::fG!xZ$f0O6i3a1!$FC$a!uT$BQBEQ!uO4Ai!uO,Ai!uO&N!uO%OO2SBP!#@-+!uJ&O!uJ5OO1Q!u:/P!u:<!tw-Aj!tw%!tr-CQBD!tr6k!tr-k!tr&Q!tr%RO2SBS!tr4R!tr+!zr+fBQBR!wB-!{3,2SBT!u2,S!#N]1!u6'!s:+!wN1!sQ-!zb'T!uV&l!uV/f>!'Lq+i3b3Hms!s?$b!s+,2C!s29!s+'i3c4__rc!s4$c!t<$bi3d4Hinv!s4$d!$&N&11!$&N4012Ci3e3Hfr!sS$e!sSEf2H!#U5$f!sRC!sL$]!$'u'!sL-12X000i3g1e!u-$gi3h5Hacc!uu%hi3i4Hac!uK%ii3j4Hsok!s4$ji3k3Hf!ut%ki3l3Hv!s3%li3m5Hpin!sk%mi3n4Hsc0!s4$ni3o3Hs!sx%o!#W1<!#;e,6}g02OoO1!#;l'!#3O'0!sC%QOO1g02Rop,1MO1!#6e60QBH!#Uf=BN!sC?Q!#UmGBN!#T]/Am!|#-m!#<>$!sF0n!sF-n!sF5@M!sF,@M!sf6o!sf-o!sF52G!sF,2G!sF/BQ!s/'HQ!#V1;!#V-9!yb%O2ei3p3D3!&,r$pi3q2D!$SY$qi3r3D!'Hg$3ri3s4AmF!sM%si3t4AmZ!s4%ti3u4AmS!s4%ui3v3R!sv&vi3w2R!sv%wi3x3R!sv&x!sE%!s?%!s8%i3y4AmZ'!s4$yi3z4AmS!s4%zo").
Qed.
End Tail.
End FXG.
