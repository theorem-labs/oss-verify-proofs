









From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflCallC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflArmT6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA1.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_InflG1BdA1 () := KReplay.lz_vm "#$6HC;9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr27LayoutA8amem_rngK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3C<!u[h3J6A;InflA_Tab1aBia_shadow_of_rangeC56Stdlib6ZArith6BinInt1Z3add!sC<>pow_pos_nonneg!sN<2lt!vv@1!s`>!ti>powI!s}+4Init5Logic4True00!s_<:pow!u%'4!sJ&9micromega9SatDivModCZ_mod!sP&!uZC6modulo!swCdiv!swJ3divK!uU72eq01!uo29Datatypes:comparison!uy>7!sL%eI!w]?0K!t3;4list01I!uc5:ZM!s1';!tB%!zv$00I!srA0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!tg8!sp22K!v>A!t[F7!#34=N!t/>6option02!uCI3!tXE3!xz<8B!v|&!sH6!{k-CZ!sT$Checker_sou!yW?bool!},?!sF$1I!~t;0!tZA=!tZ0!sR6!|a&4f!{L5!t3%3and00!#<jjShadowA3SHB!syr9!#:}'C!u=76eq_ind!#<MjD6A9!tG%Sym=!#<H+!#7g:!vd$!#;:<7div_pos!~bF3!#64?!t1=Bdiv_lt_upper_bound!t<F6!|>E5!zZ9or!#:&=3mul!vF,5Lists7ListDef6Forall02I9!wrZ2E16SymEx28sideco!{$$!stgc_denot!y\n6Segs6a8s6a_segs!tu_9!tu%Tac3mkEC!#3Y:3app!#=}A2!tUi6NoVal!uJj2F0!v;jF0'K!yro5!st_:!st%Expr4e!#<;@3nat!sEC1!tZp1!vFp1K4ELinuxProcessSemantics5Riscv5Instr;branch_!sX%!}l`MemRel<cell_read_at!#8j78!#8j$_r!#?&H!#6b<6of_nat!sF<9mod_small!#<x5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!vE9!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!{z@0!#At9x00I45stdpp9bitvector;definitions2bv!#L4=!#EQ&0C8!zcZ8PropExec3rdnC!}oi2zw!spked!#HEC1C!~1:?!s<26BvBase=bytes_le_to_Z!#Blw6sh0_r!#Wh<7add_0_r!#?fB1!#>pe9scs!#>q%!#:Yg=!tj%_o!~x%!z6d4getrK!{jD1!#FR7!#Yj$1!uPi7pins_ok!#M?<prod00I!#:}n!#N5=!t<$1!|Xkvv!vDi8vb_go!#B1k8f!sup7rg!su$!#I/e6region00K!srm1!#SkA2!~Of7flat_ok!#HK<snd!t6f6sok!t5@fs!#3yi8!xC&!y:]4LibA5ExecF6acc_in!sqg<rng_acc_litZ!#S_@mod!#@_73no!#C2<=mod_pos!#S1$!sMAneg!sM25!#@[$PreOmega1Z;div_0_r_ext!sL>mod!sL'K!#Zw?!#e@/3!#F7C5Psatz!#T}7!sO84!#UN=3Pol!#o4>1Z!t_M2!u\N2!s{K5!sOK7!tLN1!#Yn?3!#YBE7!#E]75False!#WF`7!}d%F7accs_ok!srg8run_accsC=!}c[!#t@3:InflG1BdA13FXG6ibdL_C!#4Vh4RVal!sqi;entry_state!#6`;6length!w1g<symexF!#gP$!#\Jt7s6a_rom!#<9e9sym!v6%01!#=|fs!w0$!#C\`!ti5!#`zf3runC!#WU?7Prelude5bvmap!#>zfreg!}tc!vw+_r!#b'k6reg!#=K^!#DR0changed!stjsr_pins!vQf5sr_i!#Byginv_ok!{9\!#@r,7mstepsF!#Vaf4mk!#DA`!uU&4s_pc!snf9mem!#Ryd!x'+_log!$$h=N00C!#RE?;bv_unsigned!sPA5bv_eq!sJA4BvWfK!#\d:1!#<A|5ibd_A!$2cm9InflCtx6a9pca_leave".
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


Definition ibd_A : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x5630)).
Definition idn_A : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x5b2c)).
Definition ibdL_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_leave] [].

Section Lv.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA ZP : Z).
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis HZa : ZP mod 8 = 0.
  Hypothesis AmZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ZP 112.
  Hypothesis Zz : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M ZP 112.
  Hypothesis C416 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 416) 8 ((ZP + 24) / 2 ^ 3 + 2147450880).
  Hypothesis FpF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 672.
  Hypothesis FpZs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Local Ltac pre :=
    pose proof AmZ as AmZ';
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (ZP + 24) ltac:(lia)) as R24; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in R24; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in R24;
    pose proof AmZ as AmZ2; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in AmZ2;
    assert (DZ24 : 0 <= (ZP + 24) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).

  Lemma ibd_lv :
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ibd_A) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_leave) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using All.
    ltac2:(KReplay.run1z (kr_t_InflG1BdA1 ()) [] "#&9qp%1p%2p%3p%4p%5p%6p%7p'2p'3p,3AmZg0000p,2ZPg001HS10g001fS11Q!s%'g002KS12Q12g0030S13O1O1S14O1S15O1!s$%S16O2S17g003Ug005?S18!t$$Q10!ss+Q12Q!sf'9!s_':O2S1;g005\S1<!sU'!sL&=!s6$!s\,>O2S1?g006DS1@g006`S1AQ1=O2S1Bg007>S1CQ1AQ1>O2Q1@Q1Ag007ZS1DQ1=!s<$S1EO2S1FpB1000S1G!s/'HQ!sa&!st$Ig0087S1Jg008SS1K!sf%f1O3pB0000i202HapB0120S1LQ1IQ1J!si'!t1$M!t$%pB1!sI$NQ1<Q!uI&!v&%2Q!vf%OO1S1PO1S1QO1S1RO2Q1B!sq'R!u?'Q!u:&RO2S1SO2!u-'T!s/%!tO'!tw%R!tw,!tq%!tn1!se+!tk%!th-2!s%-!wO,UO1S1V!s2%WO1S1XO2S1Y!tu-X!tu3!sH$Z!tu,[!s/'\!tx1X!tx3S1]!t{1Z!t{1S1^!t~4!zH$S1_O1S1`O2S1a!ti-`!ti3!sH$b!ti,c!s/'d!ti1`!ti5e!ti1b!ti3fg0097!{a6!vg&gO1S1hO1S1iO2S1j!so%!sV$O2S1k!t#'iO2!s1%g009hS1l!sy&!s\$mO2S1n!tG+!u1$og00:HS1p!sO&!z@$qQ1kQ1M!sp+;9S1r!sG/s!u6-!sm$tQ1pQ1;!sE&u!t]';O2!sn+Q1r!sH,vO2S1w!sj1xf4g00;VS1yg00<0S1zg00<VS1{!|n'!{H$eS1|O1S1}Q1cf7Q!s3%~Q1[f:!s3%20Q1Tf=!s3&1Q1Gg00=7S22g00=US23g00>5S24O1g00>aS25Q!s3&?AS26Q22f1O2S27g00?_S28Q22!sE$@=S29g00@aS2:!s;'ALS2;g00AkS2<Q2<g00BKS2=g00BkS2>Q!sQ&Q2;Q!sG$Q!sB$COS2?!sB:D3S2@Q!u#$D^S2AQ22Q1AO2S2Bg00EAS2Cg00EhS2D!sA$3O2S2EO4g00FKS2FO7S2GQ!t,9Q!t$$Q2EQ!sk$FkS2H!s7$!t4%=O2S2Ig00GNS2JQ1WO1O3S2KO4Q!s~%LO7g00GlS2MQ2<O1Q!uX9!tLBBg00HNS2Ng00I5S2O!tb'!tT%:O2S2PO3S2Q!tG+R!syBQQ2CQ!uB&IQ2JQ1QO1O3!sf&O7O8g00IX!si,!ua$Sg00J:f0f2Q!z7$JlS2Tg00KLS2UO2S2Vg00KlS2WQ!s>$LFf0f2O2Q2UO3dg00M2!wd%f!t:$S2Xi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124!xc%MQS2Y!#4+$f0O2S2ZQ1@f0Q1ZO2S2[O2Q2Y!|e'8f1!vN&\O2S2]Q1@Q2\Q1SO2!#3m/4f!#=L$p,2HZO2i257__arith!tV$5i268__sat427!s8$6i27!s8'5!s8$7i28!s8'3!s8$8i29!s8'1!s8$9i2:!s8&1!sn%:i2;!s8'8!s8$;i2<!s8'9!s8$<i2=!sn'0!s8$=!st'>!s>'2!s8$>!tF'?!s>'4!s8$?!tp'@!s>'6!s8$@!uB%!vQ'g00MlS2^g00O?Q1;O1S2_!#88$2_!#88&!#7$'OO1O1S2`O1S2aO2S2bO2O2g00PXS2c!z$$_!s+$!wT$2^f0!sq$f0Q!sP%i2A1z!xG$Af0Q18Q1v!#8-0!s%G2!s%CP!#B/&!s$QS2dO2S2eg00Q4!v%$O6!u@+Q2e!v4&e!uB$S2fO2!#D/$Q17g00RWS2gQ1w!zd$v!vX4!#>4$2hO1S2iO2S2jO2S2kg00S2!#8V$Q1?Q1HQ1LQ!#@r'!w&%l!#<s+2a!#<s'2!#<h+2m!s/'n!#<h/2a!#<h32o!#<h/2!#<h22pQ1YQ1\Q1]Q1^Q1aQ1dQ1eQ1fQ1jQ1oQ1qQ1tQ1uQ1xQ1}Q1cQ1~Q1[Q20Q2mQ21Q1Gp-0!xr$3Q24O1Q!#9C%Q27Q!#9/%Q29!#4f8!#679Gg00SSS2q!sE7f3O6S2rO7S2sQ!#7%'RO8Q2SQ2X!{T$!}@%!|>%3!#3^$i2B4__p!#3l$B!u%'YQ2Z!#;1$tQ2]!#33-!s+$Bf0Q1@!#>8%ZO2!#3F,3S2u!t-$!~x%!|z%!~N%!~B%!~6%:!s+$;!s+$<!s+$=!sD->!sV-?!sh-!}j&!y802lQ2nQ2oQ!wyg!ws3g00T7S2v!w4&!w}'!#:`@!#9e3!#K8&O3S2w!#9m%!w\;Q1Ff!#5?$!v_~S2xO4g00TU!}%&2jQ2x!vu=!};%!}e$y!};-i!};,j!};,z!s/'{!};1i!};5|!};1j!};3}!x@Mp-0!|~[g00UA!}?Pr!xqB!#@C16O2S2~O3S30Q2N!s<&2dO2S31!#?l'!t;<!~L94O6!tSA!t:&K!#@u+7!~u,!#AfCg00UeS32!s7$w!{502hO1O3!#Av+!#3gA!#3_$i2C4__p2!s4$C!ws+g00VHQ2Yf1!xr$8f0!vL%33!v>$O2Q2Yf2Q1CQ33Q1ZO2!#Ib$@Q2\g00VbS34!z}%!#@b2!#4U$!s+$Cf0!t'$!#<Ms!s%2!stAh!#<J%35!#<[136O1!s$a!#OU%Q1k!s0$f>O!#A0$5!#3/di2D!#Al&!sJ%Di2E!s8'!sh%EO5O4Q2YQ1wQ2kO2g00W?S37g00W`S38g00XnS39g00Z:S3:p,1Mg00[Up,1Rg00\_!xv%]<S3;Q22p,2FAQ!s1$Q2e!~+$2!z/%S3<g00]\S3=O3g00^iS3>g00`2S3?O4S3@O3S3Ag00a<S3Bg00bJS3Cg00cXS3DQ!s%~Dg00d7S3EO!xA$FO1S3GO1S3HO1S3IO1S3JO1S3KO1S3LO1S3MO1S3NO1S3OO1S3PO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3XO1S3YO1S3ZO1S3[O1S3\O1S3]O1S3^O1S3_O1S3`O1S3aO1S3bO1S3cO1S3dO1S3e!{o72Q!#_$$S3f!ym,S3gQ3LQ3C!uX$!sc$hO1S3iO4S3jQ3;Q38Q3BQ3iQ1A!sJ$EO1g00dVS3kQ1AO1O4S3l!sO%g00edQ2Ug00g2Q!sF&Q!sN-mQ23Q38O1O3S3nO3S3og00gdQ!yH%Q18!y/&gO2S3pQ3L!y4$ep,4C416g00i4S3q!yL'2Q2W!s2%f0O!#48$A!#:~;2yQ2{Q2|Q!#9gN!#?%3zQ21Q2mf@!#V_$3rQ1G!#:-B!#9<G3!v2$sg00iRS3tQ3s!#?&A!#P@'!u{&18f0!#9f%uQ3uO3!#O^&Q1vO!s`%!#32$E!~T%!~f-!#?Yk!s+$D!s+$EQ1lQ2e!#J9%34Q1ig00j9S3vQ!|'%wO2S3xO2S3yO2g00jYQ2eQ3yg00k<!#RA+2eO2S3z!#KT%3yO2S3{!#O7$!s<+!t3-!#^,$3|O2S3}O2S3~!t'$kgQ3zQ3{!s+$~g00lP!s1$zQ1yp-0Q3zO2O3g00m6!vq$!#9v$2f0i2F1x!w2$F!s9%!#4w$m[Q1@f1f0O2O1i2G1y!sJ$G!sP&!zt$Q1y!z\%O2Q3yQ3}g00n9S4!#@O$!s%11D!t<$!se'!s18!sJ$!sS$y!tS%n_S41!ta+oBS42Q1D!td&4O2i2H1m!sc$Hi2I1n!s1$IQ1=!s%$!tk$1=O2Q3xQ3|Q!tf834!tfE!sJ$!tf+Q!ta'Q42Q34!t\,!tW%!tR'i!s%$!tR%iO2S43Q3w!y;%ofg010KS44!tV-vQ3v!tN:44!so&3vf0O1!t8&FQ3LQ1iQ43O<OBOBO<O6!~{a<!y{$|!#k0-!s4%@!s1$}!#GD'45!s/%!#GA/3|!#j}?!se,!#j}&!#4:645Q1~Q1cQ20Q1[Q21Q2zQ3rQ2mfC!#4@$46!#4@E!#QHP!#EW?1Q2N!#4[+S47!sVBs!#MO22`O1O3S48!si+9!#FC-!#b=W!tb2:!tbS35O1S4;O3S4<!#ax,!#71E!#Y7$dQ3uO2S4=Q1@Q3u!#Y:$4>!#`H32dO2S4?O2S4@Q1@Q4?!#YA+!tR%AO2S4B!#`[4Q1vfHO!tN%5i2J!#C5%3!tf%J!#7%$!#7;,!#87}i2K!tL'!#R2$K!s+$JO4O3O6O8g010jS4CQ25g011DS4DQ2J!#GS+4EQ4EQ2YQ2Wg011gS4FQ4EO1S4Gg012IS4H!#>^%g013OS4IQ18g014YS4JQ3@Q3eO2S4K!#>t$4LO1S4MQ3LO4g015cQ4Ef0O2S4NO3!#;q$g016ES4Of0O1Q!si&iO2S4PO3O2i2L2bs!xA$LO2eQ39!#@+&3@Q3jO4eQ37Q38Q3AQ3lQ3nQ!#?w-4CQ!uF-Q4GQ!u4+Q4If1O1!#A{&O4Q!ta,Q!t\&1AO3!#4n%L!s-&Ag017B!sj&!#Z+%6Q1;p,2Zz!#@|~!#@|+Q3r!#^$_s!#QJI!}n$2E!#Q&OS4Q!tg't!|i%f1!#P46S4RQ!#]K/!#A=~!#A=/!wh~!wh2!wb5!#]jU~!#]RC!#{]$6O2!#]Z/!vn~!vn0!#]J/!vz/!vnm1G!#<B$!#fZsrQ2L!#Z@J!#Zy$!#;]'!{tI!#fY'f1Q2[!#~N%8f1!wu$!#iw2!#fe-!$#7+!#fe-!t/$!|=~!|=~!|=H!xJA!#?aVEQ2NQ!#zU'!#zRF30!#aT,!#?FGf0!#_'%:O2S4S!#EX$4SQ33!#>f%!#x=+!#O_~!#O_:O:Q18Q2e!$$B$4Tg018^Q2eO1S4UO6!#;iAQ18Q4P!sb&VO1S4W!#;x?!#=V%!#Vb%2S4X!#<0-!#=U2l!#=U0!#W6'!#KP&AO!#SU&4XQ4XO3!sg3mO4eg019?S4Y!sl%O2O6O6O6g019`S4Z!sT/!#Y4$jQ3oO3O4S4[eQ4[g01:m!tP'!sH%m!s/'l!sZ,!#Xx'O3O3S4\f0O4Q!t,04\O4S4]eQ4]Q2g!vj$DQ4;O1S4^g01<AS4_!#_f$1=HS4`Q2JQ1UO1S4a!$4u&g!#B`$bg01=kS4cO3O2S4dQ4Ip,2FAO1O3Q1Jp,2H9Q4c!#a9$2WQ4^Q!sK$Q4K!sI&O2S4eeQ4eeg01>GQ3@p,1RQ3;g01?US4f!#BV$@5S4gO2S4hg01ACS4i!w2$gQ4bQ3eO4Q23Q4h!#J/$jO3S4keQ4k!uT$!#G_%!tf%2S4l!#tK$F!$5h$S4m!#H+$!#Um$2fO2S4n!tg$Q2gQ4lQ4m!#3b~!#3b34QQ4Rf0Q4m!ts$p,3HFAO3S4o!|4$!#6S~!#6SL!uW/!u{<!uo8[Q1~!ui$0Q1c!#DTh!#q=YE!#w03_!$1o,S4pO7S4q!#<b'4p!#<8T!$0L$bO2O2S4rQ1@f1!$<u2!#<:4FAO2!xi2s!t5$!#73~!#7344!{e$nQ1JQ2g!|%%!#JS~!#JSl!x}947Q2r!#Ay,4:!#JEJt!$%,+4=f1O2Q4@!#JE6uf0!vB$vfH!#A7~!#A7~!#A7J!}bv49O7S4v!wf,9!|}U4>O2S4w!#X_%!#F3<CQ2d!#gE$4x!wv~!wvAO4Q4cO4!#;a%!#:C%g01AcS4yQ3@Q3dO2S4z!#C+%z!#3N%!sT/Q!sO&hO2S4{!sO&{!$8S%Q1J!#3~$|eQ4|eg01Bm!#?B%4fQ44Q2!sD$}Q4i!s4%Q3dQ1bO4!sH$!s=/hQ2b!#<P%}O1S4~O3O3S50O2S51eQ51Q4cQ1JeQ1Jeg01D<Q3@Q4~O2S52eQ52Q2gg01EKS53!#?k-ig01FYS54Q2Tg01GeS55Q3eQ3g!$T62!#s~/56O3S57g01I1S58O4S59O4S5:Q2YQ!t02Q!t'$Q55!#t5%10!$0:$3S5;Q!sb%<O4S5=!#>-'!#e&%p!#Lp&!#>g$56O2Q4BO2!#Y,~!#Y,~!#Y,>!$,e03gO2O3S5>!#PMWt!#c'-!sq$!}96Q!#@Y~!#@YS!#l0L4AO2S5?!#l3+4A!#l3'4B!#l3'5!#8l%S5A!#l6/4A!$4Q35B!#l9/!sk,!#l9$S5C!yK95@!#l<:Q46!yQ_!#@~,!$42N56O2O3Q2NQ!#im+!yNO4r!#Vn'!|y+!yN7!#A>-!#hy~!#hy3!s+$!#hm'!#7#,L!#3/&Q4K!u2,O2eg01IQS5DQ3@Q57O2eQ2Tp-0g01J\S5E!#4H&9O3g01K9S5F!#4h+g01LCS5G!sK-S5HO4Q!su&HO2n010!s#$20101eQ5:eQ2gQ5=Q1J!#g~/!ty'f0O2S5I!t{&2e!#5b'!u$%S5J!#g]&!#Cu%5J!#Le~!#Le4tQ!#Ax,J!#Ax~!#Axw5?Q5AQ5BQ!}j~!}j:v!}jO3s!$>v&!xn'S5K!}r`w!{g'?!yj2!#B[7!#BP$M!xN0!~%~!~%D4TQ4U!$Q8'1AQ4V!~1,P!uH2O2e!}:';!~1+Q!~+,<O3Q!~#/Q!}z,<O3S5L!}z,L!}z6=e!#DA%g01L`!#[V04f!sp%O2S5MQ59Q3;Q5MQ5<Q23Q5M!$:b%5NO4S5OeQ5OQ37Q4f!s%$g!#Cr$5PQ44O2S5QQ5Q!sw$PQ44p-0f0!sM+p-0f1g01MoS5Rp,3RNGQ4iQ4^Q44!#_K&JQ3@f1O2!$-B$f!$+`%M1si2N1kn200112G00012112M12Ni2O1a!s?&O!s?'G12I!y`$OS5SQ4i!t]%!t<$g!zh$eQ3gO4Q3LO4S5T!ug$Q!sN7iQ1AO4!#`{+S5U!v3$QO1S5VO3S5Wg01O:S5X!uH%!#[D%!$:H71!#^$$5YO!$A</S5ZQ!$8f$3wp,3FpF!$+i&w!#DD~!#DD4!#qa`5K!$JA+1iO2S5[!#qlCC!{k'!sX$!#qq~!#qq;!#lJ~!#lJ~!#lJ-!#Gx'!#7LF5>Q5[!#7<$!#BI2ZO2!$h+,!#lhQ3gO2S5\!#58'5\!$qt%8f0!t%%!#lw0FA!#lw~!#lw=!#4'5!$&y$O2S5]eQ!s&'37Q5QQ5SQ5UQ5V!#A0/!#4n6f0!$%~-!#A$'!~w'Q18Q1sQ2dO!#;f$5O1S5^Q2e!sZ'Q3v!se+1S5_p,4FpZs!~j&5_!~j~!~jz5K!~_O!#;T&!~d~!~d<g01PKS5`!$xa+g01PlS5a!$E_&EQ1AO3S5bO1S5c!s<%!sT&8Q!$Tz$1sO2Q!$z?'EO2S5dO2O3!#@:$g01QES5e!sE,Q1F!#>Y+5!y-$@Q5d!sB$!#@p&g01QlS5f!s\/@!t\&2S5!#nA$!s7$!sg%C!sg$A!sg0RSS5h!sg-5b!uK's!uK$!sO+S9S5i!sO75d!#w_$!sQ&!{-$2Q5d!s+$`!${K&Q!v6'!s7$!v4+v!v4$!${p'5j!v2,Q5e!sc+!v'0j!v'&j!v'0Q5f!t:,!uq/j!uq&j!uq0Q5h!sU,!uj+v!uj-Q5i!sH55jQ1;!ua,v!s:&!ua$!v;&iO2Q!y1,i!y1&kO1!y-6iQ!%#P'iO2S5lO2Q1m!uz0!s|-!$-F%!sP$m!uX$n!s:$m!s:$!v#-!sZ2i!#xu%Y!s4'm!#7-%m!v13!u9/k!ui'l!v31!sJ71m!xr15l!s<%Q22f5Q1yQ1zQ!%$f%!tx$Q5meO1Q2YQ5I!#nk%!s>$f=!sS1!xN$Q1FeS5n!sV%!#Pb$8!uP$f8!sH&fEQ!sF1@!sF%@!sh+!#sU]22!s%63;Q24g01S_S5og01TKS5p!#y$$U4S5q!s1&]!s-%V>!#La'rg01V\S5!|3$3LO2S5tO3S5uQ!sf$Q!s?&JO2S5v!s:1IO2S5wQ!t'$Q5r!s='!#8d%2S5xO3S5y!#|n$g01WES5zQ!te'X1S5{!s1&ZQ!#Be'|!sm'E!#_e$}!tB1MO2S5~!s:'w!s/'!tQ2GO2S60O3!sb1FO2S61Q!tD$Q5|Q5xO3O3S62!tp%!tr$YCS63!wi$!vp$Q5o!sj'!v/'60!s/'1Q!uS'Q!uN'Q!t~,!ts+t!ts4vO3Q!tD,Q!t?&!#:b%!s9$!#:f%g01YoS64!t=$!s+-!%/J$7O2f3!#;1&O4f!s>'5O2O4f1!sR04O2f7!s2&6O2!#k5$!#dlA!$l491ZMS65!#D+T5[Q3tQ2B!#C9&6!#T\I!%01$gO2S66!sh$!#Tm$2!sz&!sF&h!#__$!s3%UO2S67!$jZ/!t9'!$N7l!#g\%!t@%4O2S68!#FWG68Q2CQ!$tP'!$:+-!wOOQ!wJW2w!wJ2S69!#Y'N66Q2PO3!wM32w!u~'!%;:%2S6:O3Q68!wJ~!wJ49O2S6;!wJI;!wJj!v\J!zx52wQ2EO3Q6;!vAO!t2@7!xJ0!sr,!$VSVs!#N0+6:!$dI$6<!#NvM6<Q!#_4&!#_U15^!#Nv/O8!s$,!#O&@i2P4__x!#Kq$Pi2Q4__x!sB%Qi2R4__x!#_w$Ri2S4__x5!s4$Si2T4__x6!s4$Ti2U4__x7!s4$UQ!#<;75kg01[1S6=!#>}%2WQ22f3!#A\'f7O2f4!#AM,!#>#'6!#>#$6!#>#&5bQ!sl'S6>!#@+&8f5Q1:O2!#EO'f4O2f8!sw77!sw%7!sw'!sk'f7!sc,5O2f9!sc/!sG$8Q1AO3!sp'8f6!$X;$6?Q18f7!s3&@!#BX%8Q6@!#`r,18Q6?!wq%!#th-!s+A!#cd&P!s+$Q!s+$R!s+$S!s+$T!s+$Uf0f?fEfLf>p,2ZPfFfMfDf<fKf;fRp,3HZaO!#M0$!#Ml$!#MNYi2V2H!#N\$Vi2W2H!st%Wi2X3H1!yv%Xi2Y2r!s2%Yi2Z2q!s2%Zi2[3H1!$x-$[i2\3H1!#e~$\i2]3H1!zW%]!sk'^3H1!t9%^i2_2r!s2%_i2`2q!s2%`i2a2H!tu%ai2b2H!tu%bi2c2H!#OE$c!to'd2H!tI%di2e1r!s1$ei2f1q!s1$fi2g2H!t^%gi2h2H!t]%hi2i2H!u8%i!s+$Vi2j1H!s1$jO:!#fa'!#Ug5!$Ci,O2S6AeQ!s&'4Y!#VW$!$BD$g01[NS6B!sg&!#ei$5QQ5TQ5WO3S6CO3S6DeQ6DQ1yQ25!#b\$6EQ6C!$C`$6Eg01\ZQ3:g01]gS6FQ3OQ2UQ3;Q2TQ2UQ23Q2TO1O3S6GQ3;Q4FQ4gO1g01_HS6HQ3iO1!s>-Q6H!$ET'1Q23!s>'!#g0%6Ig01`S!#cl,!%#1-!%#=4!s8-!#d&2!#d0%6J!s73KQ4jQ50g01aeQ22Q3<O2Q5NO5S6LO7S6MQ!v6%NdQ6Ng01bEp,2fxQ3:Q!uu%6GQ6I!sk%Q5N!$C?$<Q3=Q3>Q3?Q6KQ4IQ6KO1S6O!$_n%cVS6Pg01e0!ut$!uT2!s/$!tw5!wR$R!v[$gQ3C!#Zi%!s4+!#Zo&!s9-F!s40G!s40H!s40I!s40J!s40K!s40L!s4,e!s/'!$zI&!sK+O!s40P!s40Q!s40R!s40S!s40T!s40U!s40V!s40W!s40X!s40Y!s40Z!s40[!s40\!s40]!s40^!s40_!s40`!s40a!s40b!s40c!{K&g!$K`&!s$]Q23g01f?S6!vS$DQ3h!t9&!$4{1!%1JR!s%~Q!%1?d!s$?S6TO1!$7a7!u{%6TO1S6U!sJ8E!vG3!sN$!t#+V!sY6!#d{%!sB8F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=%!$@O$!s$cQ3;Q54Q57!s/';Q23Q5!#XY'3!#~1%54O2!#5R$54!#4U%fQ5QQ4gO2S6WQ4i!s4%Q5U!%4`+Q3;Q!sB0TQ3iO4Q23Q6W!#6@%9S6XQ4\!#o`&yQ4fg01gKS6YQ25!$[J$2S6ZQ4iQ!s9,Q!s[$O4S6[!#@g%Zg01hZ!#=k+2U!#=n%6LQ!$\:&8Q6[O3dQ2V!t7$^Q6OO2f6f5f4f3f2Q3qQ6EQ6C!s+$!#BD+f0O3i2k1lpB012kf1Q6Mf0O6ONQ4Cg01iaQ4aQ4^O2S6\Q6\Q2Yg01jMS6]!$5]$kXQ6XO1S6^f0!#J3$4DQ4aO1S6_Q2!%^Z$1lbS6`f0g01mog01o=Q4jg020KO2Q6^!#L>$8O3S6aQ!$\q%_f2!$O/$_p,1Rf!vF$bO3S6c!#J4,e!t\$21T!$'O,6XO4S6dg022^S6e!s@$3RNGg023lS6fp,2fxp,1RQ!#A#$Q6PO5S6gQ!sA&f0Q4I!$&`$g0253!uT$O2O1S6hg026;S6i!$^A$Mg027H!sF%3S6j!sp$O4!#LH$S6ki2l1R!vu$lS6lO2Q4CQ6\Q6l!s/'\Q2YQ!tq-Q!tT3!#B4$m!tu+O4Q!vs'Q6`f0!zB$_Q4`Q!$a,$5YO1S6nQ4c!{E%6_O1S6oO3!v~+pQ!v_0fO2i2m2R'!tu$mS6qO2S6rf0!tn$k!tn$]!vt$^f1!xL%6_Q!wl/3!wl$6b!#P1&!w^+Q6d!uR;1Q6hQ!vN0Q!tB%!t9'3!t986!t9V4!t95!t#57!t#V5!t#2!u8&!t#19!t#V8!t#3!sT@9!sT0!tS&!sT<<!sT2!sL9=Q!z10S6s!%6M'!sX<!|A'Q6RO2O1Q!|2+!zE$SO1O3!tDB>!tD1!vO%ef0O1Q6sg028QS6tQ4D!$m0$Df1O1Q!$i$%Df2O1f1!#4-$WQ22g028oS6uf3f!ys$u!ze%O3S6v!#Wp-Q6u!#3m%!s/$0!#fh$!sx$3O1!sA$!x$&S6wQ6v!sB&4O1!t$$!#y%'29Yf2!tO%f0n20!$9+&12!s-%0i2n2b!#\N$ni2o2b!%_U$o!s+$IS6xQ!uR46w!yD$n!s+$o!s+$IS6yf0Q4;!~P$;Q6K!~H$S6zQ6O!$%W%6K!$oM'6u!sK$zO!s1+OO2O3d!%P+%jS6{!zi'!su,g02:=S6|!s7%O2dO3Q6OO3S6}Q3q!#9N$!s+$!x4/!#6S+f0!#6R,~!xK+@!xK1i2p1b!ur$pf1Q6zf0O6!sx;Q6z!sy,70!sy+?!sy1Q6xQ!v<2Q!v<%71Q6m!v<'Q!v<271!v<,m!v<172!v<1QQ4cQ!v7&Q!v7&mO3S73!v7'm!v73!t}-B!v8-O4!ur+71!ur4!s[-AQ71!s\-g02:`Q6\Q6qfBQ2g!|Y;B!v93_Q6p!#4D+D!#4D6fQ6{Q6}Q2c!u;$z!xR4!x;,D!}`3012pQ72Q73!se&71!v$>E!v$72Q6mf0O!#]E$jQ6O!s3,f:O4O4i2q3Hm!$Pl$!#]C$j!s2/i2r4__r!#^#$r!s{$qi2s4Hinv!s4$s!%EC$n211!}S$1012!}\&!sF$ji2t3Hf!sa%t!sSEu2H!#=r$u!sRC!#<I$!sL'0!sL-12F!~z$v1e!u-$vi2w5Hacc!u]%wi2x4Hac!uK%xi2y4Hsok!s4$yi2z3Hfb!s3$zi2{3Hv!s3%{i2|5Hpin!sk%|i2}4Hsc!#ac$}i2~3Hs!sx%~!#?n<!}5-4Ig02;:O!zG,!x8+0!sC%<Z!sC-!#@1?6n!|R'aQ6n!|R&!#@,+!#@&3!vY%O2ei304DZ2!}Q$30i314AmZ2!s4$1i323R!sA&!s9%2i334AmZ'!s4$3o").
Qed.

  Lemma idn_lv :
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw idn_A) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_leave) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1 /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 26]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using All.
    pre. unfold idn_A, pca_leave.
    symexF_open s6a_segs ibdL_C 12%nat [true] [RVal (EVar 33%nat); RVal (ELit 0)]
      [(9, EVar 32%nat)] [(32%nat, 2^59); (33%nat, 2^60)]
      NoRegions [FA; (ZP + 24) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflate + 0x5b2c))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DNLV" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-DNLV" T end; fail]|].
    split; [rg HR (26%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.
End Lv.

Lemma disp_BAD : forall flush w, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.dispatch OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 flush w = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_BAD w.
Proof. intros flush w H. cbv beta iota zeta delta [dispatch abind gs]. rewrite H. reflexivity. Qed.
Lemma disp_DONE : forall flush w, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.DONE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.dispatch OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 flush w = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_DONE w.
Proof. intros flush w H. cbv beta iota zeta delta [dispatch abind gs]. rewrite H. reflexivity. Qed.
Lemma ibd_A_eq : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD = ibd_A. Proof. reflexivity. Qed.
Lemma idn_A_eq : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.DONE = idn_A. Proof. reflexivity. Qed.
Lemma arm_BAD_run : forall s c r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_BAD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ALeave (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_ret r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_DATA_ERROR)).
Proof. intros s c r. reflexivity. Qed.
Lemma arm_DONE_run : forall s c r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_DONE (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ALeave (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_ret r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_STREAM_END)).
Proof. intros s c r. reflexivity. Qed.


Lemma LXA_ret : forall v s c r rc, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> - 2 ^ 31 <= rc < 2 ^ 31 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_ret r rc)).
Proof.
  intros v s c r rc HX Hrc.
  destruct HX as (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10).
  exact (conj X1 (conj X2 (conj X3 (conj X4 (conj X5 (conj Hrc (conj X7 (conj X8 (conj X9 X10))))))))).
Qed.



Lemma arm_leave_rc : forall (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs)
                            (R R1 : bvmap 5 word) (M : word -> option byte) (rc : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ENTRYA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) R M -> - 2 ^ 31 <= rc < 2 ^ 31 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw rc -> (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 26]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ALeave (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_ret r rc))) R1 M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_leave.
Proof.
  intros v RNG s c r R R1 M rc C HE Hrc G26 FR1.
  pose proof HE as (HM & HX & (HF & HV & H26 & H10) & C512 & _).
  pose proof HV as (V17 & V23 & V5). cbn [w_r] in V17, V23, V5.
  pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F15 & F3 & F4 & F1).
  cbn [arm_postA]. split; [reflexivity|].

  split; [| cbn [w_r ir_put irset_ret]; split; [lia|]; split; [intros x H; exact H | intros; reflexivity]].
  unfold loop_postA. cbv beta iota.
  split; [exists (ir_ret r); cbn [InflCallC.lfix wset_r w_r]; destruct r; exact HM|].
  split; [exact (LXA_ret v s c r rc HX Hrc)|].

  split; [split; [reflexivity | split; reflexivity]|].
  unfold LREGA_leave.
  split; [apply LFIXLA_of; unfold LFIXA; iaA_keepr; repeat split; assumption|].
  split; [unfold LVARSA; cbv zeta; cbn [w_r ir_next ir_have ir_hold ir_bits ir_left irset_ret]; iaA_keepr;
          repeat split; assumption|].
  cbn [w_r ir_ret irset_ret]. exact G26.
Qed.

Theorem arm_BAD_simA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_stmtA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD.
Proof.
  unfold arm_stmtA. intros v RNG w R M C FP Hm HE PI.
  destruct w as [s c r]. cbn [w_s] in Hm.
  rewrite (disp_BAD (ca_flush v) (mkW s c r) Hm), arm_BAD_run.
  pose proof HE as (HM & HX & (HF & HV & H26 & H10) & C512 & _).
  pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                              & HI0 & I47 & HNI & AmI).
  pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F15 & F3 & F4 & F1).
  pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
  pose proof (ia_fs v _ _ 416 _ HM ltac:(unfold ia_fslots; ia_inl)) as C416.
  rewrite ShadowSym.shadow_of_div in C416. unfold SHB in C416.
  pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpZs v RNG FP C) as FpZs.
  destruct (ibd_lv M R _ _ RNG F9 HFA HZ HZa AmZ Zz C416 FpF FpZs) as (R1 & MS1 & FR1).
  exists R1, M, pca_leave. split; [rewrite ibd_A_eq; exact MS1|].
  apply (arm_leave_rc v RNG s c r R R1 M Z_DATA_ERROR C HE ltac:(unfold Z_DATA_ERROR; lia)
           ltac:(iaA_keepr; exact H26)
           ltac:(intros q Hq; apply FR1; eapply reg_in_sub; [| exact Hq]; reflexivity)).
Qed.

Theorem arm_BAD_simAT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmT6a.arm_stmtAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD.
Proof. exact (arm_stmtAT_of BAD arm_BAD_simA). Qed.

Theorem arm_DONE_simA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_stmtA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.DONE.
Proof.
  unfold arm_stmtA. intros v RNG w R M C FP Hm HE PI.
  destruct w as [s c r]. cbn [w_s] in Hm.
  rewrite (disp_DONE (ca_flush v) (mkW s c r) Hm), arm_DONE_run.
  pose proof HE as (HM & HX & (HF & HV & H26 & H10) & C512 & _).
  pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                              & HI0 & I47 & HNI & AmI).
  pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F15 & F3 & F4 & F1).
  pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
  pose proof (ia_fs v _ _ 416 _ HM ltac:(unfold ia_fslots; ia_inl)) as C416.
  rewrite ShadowSym.shadow_of_div in C416. unfold SHB in C416.
  pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpZs v RNG FP C) as FpZs.
  destruct (idn_lv M R _ _ RNG F9 HFA HZ HZa AmZ Zz C416 FpF FpZs) as (R1 & MS1 & G26 & FR1).
  exists R1, M, pca_leave. split; [rewrite idn_A_eq; exact MS1|].
  exact (arm_leave_rc v RNG s c r R R1 M Z_STREAM_END C HE ltac:(unfold Z_STREAM_END; lia) G26 FR1).
Qed.

Theorem arm_DONE_simAT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmT6a.arm_stmtAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.DONE.
Proof. exact (arm_stmtAT_of DONE arm_DONE_simA). Qed.
End FXG.
