                                                                                                                   
                                                                                                                                                                                                               
                                                                                                                   
                        
                                                                                                             
                                                                                              
                                                                                                                
                                                                                                                    
                                                       
                                                                                                       
                                                                                                                       
                                                                                                                  
                                                                                       
                                                                                                                 
                                                                                                              
                              
                                                                                                                                                                                                   
                                                                                                                        
                                                                                                                 
                                                                                                                     
                                                                                                                 
                                                                                       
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA1.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_InflGzHdA2 () := KReplay.lz_vm "#$@qI47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees2E16MemRel4cellC<!snZ4D17b4DUAU3Tr23D6A6Segs6a8s6a_segsC56Stdlib6ZArith6BinInt1Z3addK!uT?2!sD=8positive!sKI1!sKG3!sK,4Init9Datatypes3nat!t7/!sE71I!sE15Logic3and00!uy<2lt!ux@1!v[=pow!t@82eq!t?>6moduloC;!x]h7LayoutA8amem_rng!s~kShadowA4shz0I45stdpp9bitvector;definitions2bv00!vb>N02!wD>eC!t'@;bv_unsignedC!xM8notI!y,;6option!tm/!sH:2!}}\4LibA5ExecF3rng!yE=div!~BkJ6A;InflA_Tab1aBia_s!wv$_of_range!tU<>pow_pos_nonneg!{#84True!{%>:pow!sf&C4!sJ&9micromega9SatDivModCZ_div!sP&!sWJmod!sW1K!|q;1!xe<:comparison!u<>7!sL%e!y2<4list01I!u$5:ZM!s1';!s|%!x;$00I!srA0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!tg8!sp2!#:%<!v>%!t[F7!t[I3!spE3!x:<8B!v<&!sH6!{'-CZ!sT$Checker_sou!xo?bool!#6Q=!sF%1!t@A=!t@0!sR6!{_&4find!#:rq3SHB!syr9!#6}'!#:C76eq_ind!#Cim9!tG%Sym=!#8H+div!#6+73and!#@W=7div_pos!}EF3!#4o?!t1=Bdiv_lt_upper_bound!{=E5!#<:<mul!u`,5Lists7ListDef6Forall02I!#Hg^SymEx28sidecond!#I]a!st'c_denot!sr_9!sr%Tac3mkEC!};;3app!#:wA2!tUi6NoVals!ssi2F0!v;jF0'K!xoo5!st_:!st%Expr4e!#95$!sto1!u`p1K4ELinuxProcessSemantics5Riscv5Instr;branch_!sX'!#8Z?!udq;!stp:!stp3!#81w6sh0_rd!#P{9x00C8!tDZ8PropExec3rdnC!v$i2zw!spked!#NwC1C!zl:?!s<26BvBase=bytes_le_to_Z!#Z[e<cell_read_at!#><78!#><$_r!#CwH!#<4<6of_nat!sF<9mod_small!#B/5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!vE9!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#G2;3nat!#Pq>add_0!xg8!#B827!~<85False!#H;-!#@{81!#@,e9scs!#@-n=!tj%_o!y}%!#4Qc4getrK!#\yC1!#G%7!#Wy$1!uPi7pins_ok!#M9<prod00I!#9Qn!#N/=!t<$1!#6sjvv!vDi8vb_go!#DIk8f!sup7rg!su$!#JDe6reg!#bD$!srm!~/g7flat_ok!#JC<snd!t6f6sok!t5@fst!#=<J>Riscv!sE+8store_ok!xci>symex_!s{'!#6q2Peano2l!#d%54Znat5Nat2Z6inj_le!#9-A7!#<P%!#S6?3!#>$<to!#>$?3sub!|ej!{n&!|e]!#iw,6acc_in!sqg<rng_acc_litZ!#Wa@mod!sG<=mod_pos!#Vr$!sMAneg!sM25!#>r$PreOmega1Z;div_0_r_ext!sL>mod!sL'!xo6!#gd:3!#DNC5Psatz06!sOK4!#Y[=3Pol!#w<>1Z!t_M2!u\N2!s{K5!sOK7!tLN!#6V_7!|D%F7accs!#4Ca!sr'8run_accsC=!|C[!#rz3:InflGzHdA23FXG7ihdZ1_C!#37h4RVal!sqi;entry_state!#94;6length!w2g<symexF!#iV$!$&Nt7s6a_rom!#>Ee9sym!v6%01!#@0fs!w0$!#@0h!sr&!tfg!u]-!#e7f3runC!#]S?7Prelude5bvmap!#BBfreg!~ic!vw+_reg!#F]i6reg!#<x^!#GR0changed!stjsr_pins!vQf5sr_i!#FAginv_ok!{9\!#@G,7mstepsF!#_|f4mkst!uUf4s_pc!snf9mem!#Uyd!x'+_log!vC\7CatExec6wbytes!#a=RZ_to_le_!sc$!$=8=N00!$3h@5bv_eq!sJA4BvWf!$-G9x01!#>9|5ihd_Z!t-}6!t-$1".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
                                                                                                                       
                                                                                                                  
                                                                                                               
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

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac rg HR r tac := let A := fresh "A" in symex_reg HR r as A; rewrite A; tac.

                                                              
Definition ihd_G : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x21b8)).
Definition ihd_Z : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x2388)).
Definition ihd_Z1 : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x23d0)).
Definition ihdG_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [ihd_G] [].
Definition ihdZ_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [ihd_Z] [].
Definition ihdZ1_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [ihd_Z1] [].

                                                                           
Section T0.
  Variables (Mb : word -> option byte) (Rb : bvmap 5 word) (wrap hold : Z).
  Hypothesis H13 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw wrap.
  Hypothesis H23 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hold.
  Hypothesis Hw : 0 < wrap < 8.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.

                                       
  Lemma ihd_t0_z2 : Z.land wrap 2 = 0 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA1.ihd_T) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ihd_Z) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [11]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros H2. unfold ihd_T, ihd_Z.
    symexF s6a_segs ihdZ_C 20%nat [true] (@nil (option expr))
      [(13, EVar 32%nat); (23, EVar 33%nat)]
      [(32%nat, 8); (33%nat, 2^64)]
      NoRegions [wrap; hold] NoVals F0 F0' RNG
      (mkst Rb (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x21a4))) Mb s6a_rom) R' HR Hfr Hms.
    all: try side.
    all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-T0Z2" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-T0Z2" T end; fail]|].
    fr_done Hfr.
  Qed.

                                                           
  Lemma ihd_t0_zm : Z.land wrap 2 <> 0 -> hold <> 35615 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA1.ihd_T) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ihd_Z) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [11]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros H2 Hm. unfold ihd_T, ihd_Z.
    symexF s6a_segs ihdZ_C 20%nat [false; true] (@nil (option expr))
      [(13, EVar 32%nat); (23, EVar 33%nat)]
      [(32%nat, 8); (33%nat, 2^64)]
      NoRegions [wrap; hold] NoVals F0 F0' RNG
      (mkst Rb (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x21a4))) Mb s6a_rom) R' HR Hfr Hms.
    all: try side.
    all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-T0ZM" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-T0ZM" T end; fail]|].
    fr_done Hfr.
  Qed.

                                                          
  Lemma ihd_t0_gz : Z.land wrap 2 <> 0 -> hold = 35615 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA1.ihd_T) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ihd_G) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [11]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros H2 Hm. unfold ihd_T, ihd_G.
    symexF s6a_segs ihdG_C 20%nat [false; false] (@nil (option expr))
      [(13, EVar 32%nat); (23, EVar 33%nat)]
      [(32%nat, 8); (33%nat, 2^64)]
      NoRegions [wrap; hold] NoVals F0 F0' RNG
      (mkst Rb (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x21a4))) Mb s6a_rom) R' HR Hfr Hms.
    all: try side.
    all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-T0GZ" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-T0GZ" T end; fail]|].
    fr_done Hfr.
  Qed.
End T0.

                                                                                                                         
Section ZH.
  Variables (Mb : word -> option byte) (Rb : bvmap 5 word) (S FA : Z).
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H29 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 56) / 2 ^ 3).
  Hypothesis C528 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 528) 8 (S + 56).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis H25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis Zs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb S 7176.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FpF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 672.
  Hypothesis FpS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis FpSs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in H25; pose proof AmS as AmS';
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (S + 56) ltac:(lia)) as R48;
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in R48; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in R48;
    assert (D48 : 0 <= (S + 56) / 2 ^ 3 < 2 ^ 45)
      by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).

                                              
  Lemma ihd_zh0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 56) 8 0 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ihd_Z) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ihd_Z1) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros C48. pre. unfold ihd_Z, ihd_Z1.
    symexF_open s6a_segs ihdZ1_C 20%nat [true; true] [RVal (ELit 0); RVal (EVar 33%nat); RVal (ELit 0)]
      [(9, EVar 34%nat); (21, ELit 2147450880); (29, EVar 32%nat)]
      [(32%nat, 2^45); (33%nat, 2^48); (34%nat, 2^59)]
      NoRegions [(S + 56) / 2 ^ 3; S + 56; FA] NoVals F0 F0' RNG
      (mkst Rb (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x2388))) Mb s6a_rom) R' HR Hfr Hms.
    6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try sh_rd.
    all: try sh_sep.
    all: try side.
    all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-ZH0" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-ZH0" T end; fail]|].
    fr_done Hfr.
  Qed.

                                                                                                                    
  Lemma ihd_zh1 : forall hd, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 56) 8 hd -> 0 < hd < 2 ^ 47 -> hd mod 8 = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng hd 80 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb hd 80 ->
    (forall y : word, hd + 72 <= bv_unsigned y < hd + 76 -> Mb y <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG hd 80 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (hd / 2 ^ 3 + 2147450880) 10 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ihd_Z) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ihd_Z1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (hd + 72)) (Z_to_le_bytes 4 (-1))) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 14]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    ltac2:(KReplay.run1z (kr_t_InflGzHdA2 ()) [] "#,>np%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000S10g000Ng001VS11p,2Mbg0031S12p,1Sg003NS13g003lS14Q!s%$g004QS15Q15g0056S16O1O1S17O1S18!s2%9O1S1:O2S1;g005[S1<Q!s%7g006:S1=!s\%>O1S1?O1S1@O1S1AO1S1BO1S1CO1S1Df0O5g006YS1Eg0074S1Fg007PS1Gf1O2Q1Ff1g007nS1HQ13!t~$!tk&I!s6$5!s%-!sB,JO1S1K!s2%LO1S1MO2S1NO2S1OO2g008KS1PQ!vM$8eS1Qf2!t+'4!sn/RO1S1SO1S1TO2Q1GO3g009ES1Uf3!sW14Q!tC%V!s_%W!s,%X!t;$:]Q!wR&f4Q1XO4g00<1S1Yg00<TS1Z!sk-!t;$[!sd%\O1S1]O1S1^Q!v>$=2S1_Q12f6!tK15Q!tx%`O1!s$%S1a!tH$=NS1bQ1]f0O2S1c!vo$Q1c!si35Q!sa/dO2O2!se$>8S1eQ1Pg00>QS1fQ1YQ1Z!ts$O1S1gO!uL&1O1g00?3S1hQ1gO1O3O1pB1000i201ypB1120g00?US1ip,3RNGf6Q1XO3Q!s6'Q12g00@]S1jf7Q1HQ!xN,!wR&kO2S1lO2!w>4!s%D5!s%I!{T$mO1S1n!v''!s$MS1o!s,%p!tp&VO1S1qO3p,3AmSQ1Up,1S!w}4!s2+9!so,r!s1,s!wM$A:S1tQ!}-$BdS1u!v:$!v,$v!x>$GQ1IO2S1wQ1_!s4$k!xW&GQ1lO2S1x!wS%S!wQ$!s/$z!sQ'!s_${g00CLS1|g00ChS1}!t0%f1O3pB0!x5$12HapB0121S1~Q1{Q1|!si'lO2S20!t$%!xY$1S21Q!tu&!uf%nO1S22O1S23O2S24Q!tz+23!tz,!xc$!sH%5O2!ty&26!s/'7!tE'!tm$23!tm,!tg&28!tg0!sk,!td'9!td'MO2S2:!tT,1M!tT,N!tI,;!s/'<!tI01M!tI5=!v21N!tI3>g00DLS2?!xu%!vR$@!sT%p,1SO2S2AQ20!sf'j!sM-B!sr-!t\$C!v{-!zy%8O1S2DO1S2EO1S2FO2S2G!w'-F!w'3!sH$H!u`,I!s/'J!w'1F!u`5K!w'1H!u`3Lg00E=S2M!{W+[O1S2NO2S2OQ2A!s_'NO2!ud'Q!sQ$!sI%PO2S2Q!ug1RQ2MfCQ!#7'$_Q1GfC!sc,TO2S2S!sq+fE!s9$!vR1Q2?Q1;!vn&T!sR';O2S2U!w</!sK,VO2S2W!tU1Xf4g00EnS2Yg00FHS2Zg00FnS2[Q!|Z&O2Q1weS2\O1S2]Q2If8Q!s3%^Q2;f;!s3&_Q26f>!s3&`Q1y!#:%$GOS2ag00GoS2bO1g00H[S2cQ!s3&I;S2dQ10f1O2S2eg00IYS2fQ10!sE$J7S2gg00J[S2h!s;'KFS2ig00KeS2jQ2jg00LES2kg00LeS2lQ!sQ&Q2iQ!sG$Q!sB$MIS2m!sB;mS2n!u#%NXS2oQ10Q1GO2S2pg00O;S2qg00ObS2r!sA$6O2S2sO4g00PES2tO7S2uQ!t,9Q!t$$Q2sQ!sk$PeS2v!s7$!t4%IO2S2wQ1ZQ1LO1O3O4Q!sv%xO7S2yQ1hQ2jO1Q!uN9!tBBpg00QHS2zg00QoS2{!tX'!tJ%:O2S2|O3S2}!tE+~!syB}Q2qQ!u8&!u,$22O1O3S30!si&O7O8g00RR!sl,kO2S31g00S4f0f2Q!z'$SfS32g00TFS33O2S34Q1PQ!s9%ff0f2O2Q33O3dg00UR!wX%f!v?$S35i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!~O$5!sr$E!#3D$f0O2S36Q1Ff0Q1NO2S37O2S38!sH$!|R%2f1!vJ%39O2S3:Q1FQ39Q25!}J0125f0p,1Sp,2HSO2S3;i267__arith!tV$6i278__sat540!s8$7i28!s8&38!s8$8i29!s8'6!s8$9i2:!s8'3!s8$:i2;!s8&29!s8$;i2<!sJ'!t$%<i2=!s8'1!s8$=i2>!s8'2!s8$>!st'?!s>'4!s8$?i2@!s8'5!s8$@!tX'A!s>'7!s8$A!u&'B!s>'!t^%B!uT%O2!ve%g00V1S3<g00WDS3=Q1;O1S3>!#7j$3>!#AT,!#>z$mO1O1S3?O1S3@O2S3A!#CF%X]S3BQ10!s[$!x5%_Q3<f0!#H$$0Q!sP%i2C1z!x\$CS3Cf0Q12Q2VQ1pO2S3Dg00Y9S3E!tU$O6!sl+Q3D!t`&D!sn$S3F!tC$Z\S3GQ2WQ1F!sl$!#CQ-4Q!#Hd%3HO1S3IO2S3JO2S3Kg00[7!#6}$Q1vQ1zQ1~Q!#?,'!uM%L!#:p+3@!#:p'3A!#:e'3M!s/'N!#:e/3@!#:e33O!#:e/!sk,!#:e%3PQ2:Q2<Q2=Q2>Q2@Q2CQ2GQ2JQ2KQ2LQ2OQ!#:6$!#9f$S3Q!#:9%EO2Q!#:--G!#:-5S3RQ2TQ2XQ2]Q2IQ2^Q2;Q2_Q3MQ2`Q1yp-0Q10Q2aQ2bO1Q!#8R%Q2eQ!#8>%Q2g!#4#8!#5P9ug00[X!sB7f3O6S3SO7S3T!#6?+~O8Q31Q!{8&!{h%!|^%4!~v%i2D4__p!#3+$D!t~&1EQ36f1O2S3UQ3:!~M/!s+$Df0Q1F!#>W$NO2!~_,3S3V!t+$6S3W!{u%!|;%!|Y%!}1%!s+$;!s+$<!s+$=!s+$>!sD-?!s+$@!s\-A!sn-!|w&!yw03LQ3NQ3OQ!x`J3QQ!x'C!w}3g00\<S3X!wA&!x/'!#:'@!#9021!#Lx&O3S3Y!#95%!wi;Q1xf!#50$!#5l$!vk~S3ZO4g00\Z!}t&3JQ3Z!}z7!~L$[!}z-I!}z,J!}z,\!s/']!}z1I!}z5^!}z1J!}z3_!xLT2M!}f&!~'&G!~'2I!#E37!x{=3\fA!#Cm$3!~5w3SQ2xO7S3a!}p,!#?wCg00]FS3bQ10Q3Y!y{03H!yv%c!#B9'!~eC!~]2f1Q!#>Q$d!#>6$g00]iS3e!y/%!#>A2!~r-!#Lv'!~r0!#@A$6i2E!#>H&!tQ%E!z:%!zL-!{<ri2F!t@'!#>N$F!s+$EO5O4Q1EQ2WQ3KO2S3gf8Q1Uf<Q1XO2Q1tQ12f=Q1aO2S3h!#3o0[Q3]Q3^Q!zU34Q27Q28Q29!zaKK!za/K!za2M!zaL26!za$MQ3!zg$D!zg&i!#KV$!zdW!#HPbQ2zQ!#HF2!vi$jO3S3k!#HF&3l!soA3kQ2qQ!#H3/!{+A!s[$!#FD3!tH$mO2S3n!{4$m!#FD7fTfRO!sz%6i2G!yM'!#DK$G!yM%!yk%!y}-!zmr!s+$!za&i2H!tR'!uZ%H!s+$G!#E5&Q3<Q3=Q3hO1S3o!#CI%o!#D9%Q!#D^%=Q12f>!uy&pO1Q!#DF&1jQ3pQ!#_n$pO2S3qQ3EQ3p!#DI1q!s~&qQ!#Ec'^FS3rg00^gS3sg00`5S3tQ!#hs+aAS3up,2Rbg00bKS3v!#Pr$bhS3w!y%$VQ!s/%1;!s/%p,2FA!s1%f?Q2a!x}$O3!s$%g00cHS3x!s0$dUS3yg00e^S3zO4S3{O3S3|g00fhS3}g00h6S3~Q!#iJ9!s%UDO1S40O1S41O1S42O1S43O1S44O1S45O1S46O1S47O1S48O1S49O1S4:O1S4;O1S4<O1S4=O1S4>O1S4?O1S4@O1S4AO1S4BO1S4CO1S4!t7$EO1S4FO1S4GO1S4HQ1p!tT$=O1g00iDS4IQ1GO1O4S4JQ3wQ!wG$jRS4KQ33g00k`S4LQ!sL&Q!sT-M!sT%Q3}Q!v=+!t3%NO1S4OO1S4P!#eh35!#[:$4Q!#dN,4RQ1DQ3~Q!s`%SO4S4T!t+,4S!}-$D!t5&!t$%UO1S4VO4S4W!sP&4Kg00lRS4XQ4LQ4V!tz/Y!sJ+Q33Q4Lg00m2Q1kQ4VO2S4Z!sR/[!tH+g00n@g00oN!su'aO1O2S4\!#e:$4]!vl-!si/^!t='MQ2aQ3sO1O3S4_O3S4`O3S4aO3S4bO3S4cO3S4dO3S4eg010\S4f!{^'!#G1$sQ1;p,2ZsQ2?Q12f?!}/%4g!#\{$4h!#4E%4gO2!#]E02fA!sR$!sO$!#K&14i!#Fg;!#:&-!#9jIL!#LU$4j!#9m%L!#9m1N!#LU64k!#AS9\!#9p+!#AL]!#Kw-!#9OEs!#96&4l!#@eHS4m!tj&3U!um&!y1$n!#@S4S4oQ!#L1&!#7-$!#7@,!#8B~B!t:+HQ4hQ!xcn4jQ!x-I!x$4!#LYV!#>'$sO2S4p!#LLC!#iA$sO2!#LT/!w9~!w9B!w,/!#Cz:!w9h1yQ3`Q3M!|A]!#JHJ!#Bd&4pO3S4q!|O$!#JH-?!#5F$r!#JFV3d!|\$2f1!x3$!#Yt2!|a&Q!#Iu&!w7-!|^~!|^~!|^S!xHB!#H%Vs!x/$!#i0'4s!#i0F4q!#Gh'!#GfD1EQ1_f0Q12f!#jL%4tO2S4uQ1FQ4t!s>&!~?$v!#8w%!#g+'O!#M{$!xX~!xXAO:g0128S4wQ2cQ1gO1S4xQ4x!uK$PQ1fQ4xO1S4yg012RS4z!#F6+13XS4{Q12g014bS4|Q!#FD%Q3!|=$!#F:E@!#F:2Q3xO3Q3yQ3zO4S4}Q4H!#H>%O1!#?q&O4g015lQ4xf0O2S4~O3Q!$-Q%16NS50f0O1Q4|Q4}!#@D'2O3S51O2i2I2bs!x%$IO2eQ!#HV+Q3{Q4JO4eQ3rQ3sQ3|Q4MQ4dQ2YQ!#rE%!t4%Q4|!sR$!t$'S52Q52O3!ss4MO4eS53!sv-TQ4cg017KS54!sQ+12!v0%4RO2S55Q1DQ1;Q1;p,4C528g018[S56!va&10!tT&1;f0O3!#i2$!}e~!}e`!|vAg0199S57!}S,!|yF!wH%tQ4tO3!|V~!|VTQ1Q!we$HQ1IQ3eQ1Tg019`S58!#M%$59O2S5:O2S5;O2g01:@S5<Q1;Q5;g01:cS5=Q1EQ2UQ1F!s=%O2S5>!#Qr$!s<+!t--!#El$5?O2S5@O2S5A!s~$;NS5BQ2UQ5>!s+$Ag01<7S5CQ2U!s%$Yp-0Q2UO2O3g01<]S5D!vx$!#\z$0f0i2J1x!w9$J!s9%!|i%=BS5EQ1Ff1f0O2O!#iu$!#bo$JS5!tl%;!|<';O2Q5;Q5@g01=`S5G!t1'!s%/H!t=$!t8'!s19H!sS&!s~$g01>FS5H!tb+>iS5IQ1H!tb&4O2i2K1m!sc$Ki2L1n!s1$LQ1IQ1I!tk'IO2Q5:Q5?Q!tf83e!tfE!sJ$!tf+Q!ta'Q5IQ3e!t\,!tW%!tR'TQ1T!tR'!x&$JQ59!y@%?MS5Kg01@2S5L!tY,58Q58!tQ:5L!tK'8f0O1!t;&JS5MQ1DQ1TQ5JO<OBOBS5NO<O6!#3'q!#iQ$!z=%O!#iQ+5?!#iQ'5@!#iQ'5P!s/'Q!#iQ/5?!#iQ35R!#iQ/!sk,!#iQ%5SQ2M!#N2%S5!$-P%fN!#NR1P!#NR65U!#5'$f3!#`~$5VQ5Pf7!s3&WQ2IQ2_Q2;!#i5$!#EE$Q!#aK~Q!$%}R]O3S5X!#`kU!$#t'!#z3+!uk$YO2S5Z!#`i2Q3!#5z$!#6L$!#`X:!#5z$!#6:$!#6Rw!s+$Gi2M!#`d&!u_%MO4O3O6O8Q4wQ!#@;-4yQ!#@-+Q4{Q12!#>E&PO2Q4R!#?+$DO4Q!#>s+Q!#>n0SO2S5[O3!|]&!#>c6T!#>c0WQ4bQ!#=6-!tdBf1!tS<fA!tG/!s-$CQ!#>i-;Q1Df?f?f>!t@%f?!tE$PQ10f@!#>N~!#>N~!#>N%sQ57!#WP+!#>IIf0!ul%!#h_&!#>E~!#>EIf?Q5;O2Q5<!s0$Q!#=n$!#4U$?O2S5\Q1F!sK&S5]!#=w$!s;+@O2S5^O2Q5BQ5\Q5]!s+$^Q5C!s/$\!#=V%5\O2O3Q!#=Q2!#8t&FQ5Ff?f?!#8p$f?!#<|&Q!#8Yw5OQ5QQ5RQ5SQ5TQ!#6e&Q5VQ5PQ!#6W~!#6W;4l!$;mEQ!#6IW4nQ1Ff1Q!#654f0fWfU!#ox&!s+$!#6:~!#6:E!s+$!#6-+12Q1;!$?X$5_g01@Q!$5x$5`O6!#6KF5[!sc$!#6CCVO2!#6@?W!#6@0YQ4a!#4a~!#4a>!#eXeg01A2S5a!#WBW57Q2!#a+&!wj$!#\:MU!#5Z%1!$YV%1AVS5b!#A%-!$#S3fTQ1NO2fTfRO3S5c!t'$!#6+~!#6+Ae!#SZ0VO!#SR$O1!yJ4Y!yJ1[Q4`f<!sd1ZO!#T89[!sb1^Q4_Q!#nH+f?Q1XQ4gf:!#;~~!#;~?4mQ4oQ!wU~!wUI!#jd~!#jd~!#jd+XO2S5d!#jdIX!#jd~!#jd~!#jd~!#jdr5dO3S5eQ2zQ!#jQdX!#jQ;!$5a&fT!#54&!sw$!#j`~!#j`~!#j`~!#j`X!$3J+5f!$3JF5e!#j`[aO2S5gO2S5hQ1FQ5g!s>&!~;$i!#j`-!#Ig~!#IgHO:!#Q<M]!#iB5!#A|$51!#Ae=^!#hd2!$&T%Q53g01B3S5j!sB%O2O6!s$1g01BTS5k!sv/!$'C%JQ4eO3O4S5leQ5lg01Ca!sm$!tK,4}O3!$'r+!s/&!$++'!$+x&!$,U+!$-&'T!s\4J!$+Y+!s$1S5mf0O4Q!tr-4}Q5mO4S5neQ5nQ3GQ1PQ1^g01E5S5o!$5@%1F<S5pQ1Z!$sF$5qQ13Q1`O1S5rg01F_S5sO3O2S5tQ4{p,2FAO1O3!#o?&^Q!sp&Q5pQ!sc&5!$n;$5uO1S5vQ!sf'w!x4$pO1O3S5x!sg>2DO1S5y!s_+zQ4{Q2V!s_%{Q1|O2S5|O2p,2H9Q3GQ5xQ5|p,3H25!s5${Q1!s5%9Q5sO4O4!$Aj$!t=&tQ4{Q!#puVA!#pu@5!#Xo$!v<2w!t<&5!#pT$pO1S5~!sL4z!sL-H!sD'|O2O2O2S60eQ60eg01G;Q5}!u+&wg01HIS61!#fB$HiS6!sS$3g01J7S64Q10Q62Q5rQ4PO4Q3wQ63Q!s=,vQ5~!s=6yQ4HO4Q2aQ63!u`'S65O3S66eQ66Q3GQ3g!u1$!#jo3!$7,5!$v:$67!$7'%68O1S69O2S6:O2S6;O2S6<!st&1_Q1G!yx%2S6=Q1F!wD%2HO2S6>O2S6?!sQ/fBO2S6@Q1FfB!$aD$6!s`$B!y9%6CO2S6DO2Q!$[U$3K!$54%B!#5r$6E!$54$6F!#cw%6E!$544D!sR&!$sm%6H!#d;16I!$5:nO!#ef$6J!uW&O!#ef1Q!#ef66K!#N`~!#;2X!#Du$pO2S6L!$Gz/6LO3S6M!#E1'SO7S6N!#AC'!$5oJ!$[5+1_Q1p!#:x%!t>$OO2f1O2S6PQ!$5~6f0Q3FQ2VfL!#@j~!#@jG6FQ!yU3!$Na:!yUF6JQ!xx<M!#[y+!$UZx!#[kD3c!#A/&6QO7!x_+6Q!$U7T!$g`$JO2O!%0n$!$Yo2!xX,2WQ2VfK!xX~!xXHO4Q3GQ6<Q6DQ3GQ2UQ6;!xl7!#3C]!xl?!#FX0!$ce%!u}BS6R!s/$!{ZzuQ1IQ!#8V$S!#uL+69!#uL'6:!#uL'6T!s/'U!#uL/69!#uL36V!#uL/!sk,!#uL%6W!#7Tn!#74$S6X!#7T%Q!#7T1S!#7T7Y!wlIiQ6T!#Pm~!#Pm$!$xn368O1!$_bX!$_X&!w<3!$<;7!$W=~!$W=9!s+$!#fO1!}M$?Q6C!s/$=Q6>!}M~!}MA4mQ4of0Q6>p,2FAp,3HFAO3S6Z!t{$!#:D~!#:DS!v/;!uu/!v;5!v/3f5Q2\O1!v,$^!#oC%!#@B~!#:HJ!%%e/E!{u-S6[O7S6\!#:[+[!#:[Y2H!#IO$]!#:^$!%421!$he32FAO2!y,2^!t5$!y,A!xa%!#:q~BQ1|!s/$@Q6A!|J~!|JI1FfW!#k_$WfU!#Ce~!#CeZ!v+~!v++!#9'gx!#8ISO!#b'=W!wX~!wXNO4!#Ue'!#Ug%!#PW%g01JWS6_!#UiTB!#Ui@6`Q4GO2S6a!#@g$6a!#F6'!tL,Q6_Q6`Q4NO2S6b!sO&bQ6:!sO;OO2S6!%Lz%6c!#3S%!sO7UO2S6d!sO&d!|$$O2!#VV'O2S6eeQ6eeg01KaQ6`Q3wQ61Q5LQ10O2S6fQ64!s4%Q4GQ3J!#V,%!s=/NQ6:!s=6OQ!#3%$!s=2UQ1N!#V[%fO1S6g!#]U'6hO2S6ieQ6iQ5sQ1|eQ1|eg01M0!w\UC!w\@Q6gO2S6jeQ6jQ3Gg01N?S6!#`j,!t=SD!xsBlQ64g01OMS6mQ32g01PYS6nQ!$jF%!#^p$!%N<$6oO3S6pQ4XO4S6qO4S6rQ1EQ!tm-!su$Q!sp$Q6nQ4PQ4R!%NU2!$io/6sO3S6t!sz&uO4S6v!szB!$j&$TO3S6w!s^&xO4S6y!s^B]Q1pQ!u:%z!s^&{O4S6|!s^BVQ1aQ1dO3S6}!s^&~O4S70!s^?}Q33O4S71O4S7!{=%S73O2S74O2S75O2S76!#[D$!{|%!%8>$_!%8l%6oO2Q5ZO2Q2?Q!#Z~&77!|P'GO2S78!#[U2F!#[U$79!$if67:!#8<lXQ!#JGH!#8<[!#Yk,!#xfCzQ!#ZP'!$i-I7;!tg&6P!v^'2f1!#k|$!#@y5S7<!#Z6'N!#=O~!#=OG77Q!x9n!$Hp%YO2S7=!$Hp,Y!$Hp+Z!#RJ'7>!s/'?!$Hp0Y!#RJ37@!$Hp0Z!#RJ17AQ2M!#Q:%S7B!#QZ%S!#QZ1U!#QZ67C!$91+7>!$91@!#Hr~!#Hr66MQ2q!#{J,7!#|7Q!#by$6oO2O3Q2z!$9s,!{@J!#ID1Q6O!%$I&1!#|N%!#3`'!{O7Ef!#3X$p!#4=$2VfQ!{W0!$:I~!$:IM!#?2+!#vv$6lQ4HO2S7F!}{&!#6G%7F!ue,O2eg01QeS7GQ6lQ6pO2eQ32p-0g01S0S7H!#7a&qO3g01SMS7I!#8&,g01TWS7J!sL-S7KO4Q!sv%7KO2n010!s#$20101eQ6reQ3GQ6vQ76!#87+55!tn'!#==$6s!#89&!~9q!#7L~!#7L$!$yWQ!{K14RO2O3S7L!#ZmWU!#7_-!sq$!#Zt6!#WE~!#WEG!x@q7=Q7?Q7@Q7AQ7BQ!#5_~!#5_'!#VO,!#4qOs!#4qY!#=0&]!#4_+s!#4_;Q!#Vg/!#4K~!#4KaPO2S7M!zg&!#4K&M!uQ,O2e!#3N%6t!#4F'Q!#4A+uO3Q!#4</Q!#47+uO3S7N!#47+N!#475v!#47$yQ75!$W,/!#zK'0O2S7O!th&1;!%A8$5ZO2S7PO!$Vd&!#m4$7P!#4Ww!#lAy!}8~!}8~!}8/!$<<Q}!#z~&TO2S7QO3S7R!}>]!$<G&Q39!y&,!#j^Z!}?~!}?85_Q5`!%Ao'!}G0SO2S7S!$Q`$!}G+S!uY,!}G-w!}G7x!}G>xO3S7T!}G,T!}G6y!}G%|Q74!#>X+12Q6H!#@P06H!#Oq,!#>^~!#>^=Q7;Q7<!#^n%2!#Pz%Y!#Pz%U!#QQ%!%cW$Q3AO2Q7VfJ!#M>~!#M>~!#M>9!~W^Q7DQ!#H#,!v`+\!v`&W!v`&X!xh'7XfM!#HD~!#HDn]O2S7Y!#HD1Y!#HD/!|V'z!|V7{!|V>{O3S7Z!|V,Z!|V6|!|V$70Q73!s/$8!#>u%DQ1d!#:`'[!#H$~!#H$~jO1Q3l!#G@R3!$2w81FfY!#n>$YfW!}U~!}UHS7\!#=1~!#=1~!#=1\!%Yk'dO2S7]O3S7^!#=1/S7_!$RU[!sz$`!{X&a!#oV=\O2f\fZO3S7b!t$$!#3k~!#3kgVO2S7c!#6,%d!#3n+c!~C,O2S7e!#3q'}!#3q6~!#3q=~O3S7f!#3q+f!#3q470!#3q$2!#yK%1EQ78Q7[!#oC%_!#gK%2S7gQ!%~{%1U4S7h!$OM-6GO1Q1@O4Q33O3S7i!#=ls!#:G^1!$pvx3lQ7_!%#oOnQ7a!#E=0f0!zr$!s]%!zo~!zoS!y%$gQ7i!#B{~!#B{?!$dF_3jQ2zQ7]O!$d;A7g!$d3~!$d3Fg01V!%$s+6GQ1@Q!#9:~!#9:~!#9:]3k!#9:&3!&Jt$7jO2S7kO3S7l!#OMfmQ7j!#OM<!#9$~!#9$XQ5=g01WIS7m!%a}'1@!#8r%3Q16O1!uH$S7nQ5D!#~%%7mQ58Q1_g01Wc!s],!sU&!%<+%!s4%O2!z$$j!s<&!sq%oO<!~N~!~N~!yR,!uQ$S7p!~^$k!~^Dn!~^OS7q!s/$!$/Ht1^!#<[&2fE!#>O%rQ!&SA/Q7r!xK$@O1S7sO2O2O2f@f1g01X!$,[&79Q!&T#$!uz$tO2S7uQ1FQ7t!sg$9Q7sO2S7vO2S7w!#=w$!sG3j!t$%S7xQ5BQ7uQ7w!sJ3!%0;,7jO1S7yO2S7zO2Q5EQ7uO1!%0i?Q7tQ7t!z5'tO2Q7vQ7z!%D}812Q!%FeD2!sS&!%D}412!%D}979Q79!tR'9O2Q7sQ7yQ5KQ!%DpKM!|N&7oO<OBO<O6f0O4Q7x!$]F%G!x5&{!%uM%_Q1GQ7{!$]C4I!%kQ:!};l2Mf!%L`$!tF%fT!#z,1V!#z,5!}jH1!#8j6g01XlS7|!sA$dQ10f2O2f!~/+O4!$]Rv3kQ2zQ!&Iq%4!~e+!%]P'7!%D[A7}Q2qQ7l!#{#5!t\9!swJ^!sw+!#:VBi2N4__x!zf%N!zC'!~5$5g!&bt'Q12Q5g!#7U$80O!$99&_Q3mf!$YP%2Q7`O!#s>6Nf0!~}&GO2f\fE!#S3~!#S3Fi2O3Hx!#7#$OO2i2P2H!%SC$P!|t%O8!$>3&7e!s+$!#KI%Q!#KD07d!z4$YJg01YjQ1d!|`$!z%$33O3!#ZL%!#M9/6}O4!#Ma371!#Ma<71O3S81!#Ma'81!#Ma52e!$@:,O4O4g01ZG!sv/!$=B$!sy$O2S82Q6qQ3wQ82Q6u!s/'x!s/'{!s/'~!s/&71Q2aQ82!$sP0S83O4S84eQ84Q3r!t/$1Q62Q10O2S85Q5LO2S86Q86Q61Q!s7$p-0f0!sM+p-0f1g01[VS87!&dH%64Q1^Q5L!$wl+!$<QSJ!$<Q?f1O2!%X\$f!%V|%Q1si2R1kn200112000012112Q12Ri2S1a!s?&S!s?'012L!y@$SS88Q64!uR%Q64!uM%!$=B$O4!$yg+S89!vi$6!sS7PQ4RO4Q1DO4S8:!sN=SQ1G!sN+;!sN=]!tK4<!sS=VQ1aO4Q1@O4S8=!xU$6O1S8>O3S8?O3S8@O3S8AO3S8Bg01\aS8C!&i;'Q2BQ!&g&'rO1S8DQ3D!#D0'58!tT+1S8Ep,4FpSs!#;F%8EO2S8FQ2?Q7r!#f2$8!#l$&7r!#:N1!#:m%!$4%18H!#:JnR!#rB$8I!#:M%R!#:M1T!$5T68J!#E<~!#E<$!#E+%!%y_D!#Hq+!#Ei'!#Pv~!#PvFS8Kg01^2S8L!&fc+8M!%?++1lQ1GO3S8NO1S8O!s<%!sQ%2Q!&B%$2BO2!&de&!sf%PO2O3!wH'Qg01^SS8R!sG-SQ1x!#^9+8P!#FO$8P!y\0S8Tg01_:S8U!sa-VQ1F!td&2S8W!sl$!s7$!sl%_!sl$G!sl/Xg01_aS8Y!sl-ZQ8N!uX&2B!uX$!sT'[g01`GS8\!sT-]!sT,8Pp,1S!sU,^!sf$0!tD$0Q8LQ!&f3&8_Q!vM'!s:$!vL+V!vL$!sN,`!vK/aQ8R!sA,b!vE1`!vE&`!vE2cQ8U!s[,dQ!v40`!v4&`!v42eQ8Y!s[,f!v--V!v-0gQ8\!sN,h!v$-`Q1;!sN,i!s_$!s=%!v#%2fS!#FB+!v'-2fT!#G'$8j!v5,1jQ8j!uN&Q1Q!s3,!t0'Q8R!s;'!v401QQ12fU!sx&k!tv&l!vI&l!vI0Q8UQ!sI&!vC0!sj%V!sj&m!sj&n!vX&n!vX0Q8YQ!sI&!v&,!#I%$W!sg&o!tt&!vd+Q8\Q!s<'!sZ,!tC$X!sZ&!&@U%8p!sZ+1jQ!s<'!sT%!#ys%!v}%fZ!vu1f[!vj/f[!vi,!s2+!vh-!s:&!vg2f\!up&!&Ag%8q!v\3!sH&!v[2f]!s^&r!vP&r!vP3!sH&!vO/f^!vD6!s;'!vC-f_!s9$f_!v7-!s:&!sG&`!v5/a!#8t%s!#4q,T!#4q%tO1!vK&b!vK'TQ1jfb!#90%Q1Q!s2+!{?,uQ8R!s=&S8!&{&'!s4$w!v\0c!s<&x!v\&x!#://S8yQ8U!sK+z!so$!th$2!vj'TQ1Qfd!sG&{!vj&{!}n2|Q8Y!sK+}Q8t!vp,e!#O4%!}t-~Q8\!s>&S90!sT-Qff!s<$ff!sS+91Q1j!s=&S9!v|'g!s6&3!w#%p!&us'94!w%,2N!w%%95!w%'!#8q,2N!&y9&!s^%6O2Q2!#8q-97Q!#8l%!sG%8!w'&!s4%9Q1EQ2QQ1FQ2P!s:$!v'+9:Q!#8j%!sQ%;!sK$N!vs/2N!t:$Q1_Q2!#8g19<Q!#8b%!sd%=Q95!uF&96!vd/9>Q!#8]%!sO%?!sO,2!#8]09@!sa$0!t:$0f5Q2YQ2ZQ!&w9$!u1%Q99eO1S9AQ1EQ7O!$mZ%!sA$S9Bf=!sY0!zV&8w!sY$C!z,+f8!yz$f8!sH&S9DfE!s`1!~]&xeS9EO1S9F!sc,!&h}$f@!sK&S9GfMQ!sL%H!sL,H!sL%H!sL+IfU!sL&J!sL,!#=Q$f!#=P&S9Kf]!sL&L!sL,X!sL%X!sL+M!#DH0!#D<,6SQ6UQ6VQ6W!#D`/!#DB/!#D`,1!#[d40Q3wQ2bg01`mS9Ng01aYS9O!%;b$bBS9P!s1&k!s-%cLS9Q!#Us&9Rg01cjS9S!sr$DO2S9TO3S9UQ!si$Q!s?&BO2S9V!s:1AO2S9WQ!t-$Q9R!s='!#H2%2S9XO3S9Y!#Ld$g01dSS9ZQ!th'e?S9[!s1&h!s_$!}/$\!sm'=O2O3S9]!tB040O2S9^!s:'W!s/'!tQ2?O2S9_O3!t~1>O2S9`Q!tD$Q9\Q9XO3O3S9a!#NX&g01fQS9b!yb$!vs$Q9N!sj'!v/+_!s/'`Q!uS'Q!uN'Q!t~,!ts+T!ts4VO3Q!tD,Q!t?&!#Hd%!tb%c!#Hk'!#\2$!#\8-3O2f2!s806O2S9df7!#\M+O4f!sa75O2S9ef4!sO,f7!sG&!s8&f7!sQ&7O2S9f!$n0%!#]CB!s=9!%cXWo!s+$NO2S9g!%cc1!#pZI!#^>$RO2S9h!sh$!#pk$b!wE$g!sF'm!$KJ$!s3%JO2S9i!%+l-!t9+!#`,l!$RH%!t@%VO2S9j!#M[&!s^@9jQ2qQ!&n7'O7S9k!tnD!wXm3Y!wM2S9l!#u+N9hQ2|O3!wP33YQ7}O3Q9jO3S9m!w@~!w@2`O2S9n!w@In!w@4o!w@Z!vRK!zq53YQ2sO3Q9nO3S9p!vGM!t5@i!xC0!#fgB!sr@6M!$Z`+7}!%Ff$9!&F=&S9r!y;HqQ7pO3S9s!sr,6M!~l&8DO2!}R,7O8!s$,!#{MENi2T4__x!&$i$Ti2U4__x!sH%Ui2V4__x!sP%Vi2W4__x6!s4$Wi2X4__x7!s4$XQ1!#<i695Q!%p?&!#H;%3!#D6'f7O2f4!#KP,!#>_'6!#>_$6!#>_'tQ8N!so+S9u!#PK+5Q1:O2!#L\'f4O2f8O2S9v!s}57!s}%7!s}+wQ!sq'f7!si,5O2f9!#Eg-x!sJ&8!#FU%y!sy'2f6!%Jy$9zQ12f7!s3&{O2S9!$l+$2Q9{!#yi,9}!s9$z!wy%!#]51!s+>!#kd'!s+$T!s+$U!s+$V!s+$W!s+$Xf0fDf_fffCp,1Sf`fgfIf>fef=flp,3HSaO!#[r$!#\P$!#\2ei2Y2H!#]L$Yi2Z2H!z&%Zi2[3H1!%aq$[i2\3H1!tB%\i2]3H2!s@%]i2^3H!#\x%^i2_2r!&nZ$_i2`2q!s2%`i2a3H!'4j%ai2b3H!'51%bi2c3H!t_&c!sk'd3H!uV&di2e2r!{X%ei2f2q!s2%fi2g3H2!t,%gi2h3H!{~&hi2i3H!|9&i!tr'j3H2!t@%ji2k2r!sE%ki2l2q!s2%li2m3H1!vE%mi2n3H1!te%ni2o3H1!uY%o!s+$\i2p3H1!vH%pi2q2r!uS%qi2r2q!s2%ri2s3H1!tr%si2t3H1!tr%ti2u3H1!tG%u!s+$[i2v3H1!tr%vi2w2r!s2%wi2x2q!s2%xi2y2H!td%yi2z2H!tc%zi2{2H!vP%{!s+$Zi2|2H!tI%|i2}1r!s1$}i2~1!$$k$~i302H!t^$30i312H!t]$31i322H!u8$!'9Q%Yi331H!s7$3O:Q!#mPnE!#mP?S9~!&QR8O2S:0eQ!s&'3rQ86Q88Q8:Q8AQ!#jN&!t7%!%]M24Q5uO!'Ry-:1Q!&Ox$59p,3FpF!$#G&9O2S:2Q8GQ!#inm8IQ!#i9~!#i91Q!#i9NT!#i4~!#i4I:3!w6~!w6A1!%rsy!$r@'!#>cF7LQ7Q!$mO$!$MK1:1!#>`/!$DzD1E!%s6,4RO2S:4O!$JZ&:4!#\I%2f!t%&!#:h$!&UB%2FA!%s;~!%s;I!#3p=9~!&EF3O2S:5eQ!s&'!~s,;Q8@!$ld/!s~7f0!sm+!va$C!#3M,!&vC&!#3',SQ:2Q!zk~!zkx!&emB!$jG$!&emR4u!yj&4t!yj%!&eW~!&eWZ!$j&'!yjBS!#eE$!yj/6eQ!s&'!yj,<Q8?Q!#}/-1jf!%n0$!#}6%q!s;%!#|Y&!s<&!#}>%8Ef=Q8FQ8KQ8L!s^'!#lg'F!#lg/F!#a0'Q!s2+!#lg-!s:%!#lg2!%;8%:!#GV$Q:!#GW&!s^'U!sH&!#lg2!#aS$S:8!#30$:8!#lg3!sH%!#lg/I!tQ&!#lg/I!sN3QfJ!s9$!$j:$!#IM$j!s:&!sG&K!s3+!#su$L!#su9M!#pr$:9!vH/Q:9!vI,!s3,!vJ-!s;'!#su5N!sx&:!uv&;!vV&;!vV3Q!sI&!#su5O!sj&<!sj&=!vb&=!#su3!sI&!#su2P!sg&>!vn6Q!s<'!#su1Q!sZ&?!sD%:?!v{-Q!s<'!sT+R!sT&@!w/,_Q8aQ8bQ8cQ8dQ8eQ8fQ8gQ8hQ!#xP2MQ8QQ8SQ8TQ8VQ8XQ8ZQ8[Q8]Q!#{{2sQ8uQ8vQ8yQ8zQ8|Q8}Q8~Q90Q91Q!#nG$!#n=$94Q97Q98Q9:Q9;Q9<Q9=Q9>Q9?Q!#k@0Q9AQ9BQ9CQ9DQ9FQ9GQ9HQ9IQ9JQ9KQ9LQ!#hP~!tO$!#c68!#b2&!#c4&9df3Q!#b3$!#b}19e!#cD-!#bc'4O2!#b^~!#b^57Q!#bS]67O2S:A!#Z`27Q!#\j&8!#bS-!sS$B!#bSM!#a,[!#`?P:AQ3j!#`?$!#_~M!#^X~n!te&57Q!#^?j:B!#^?O!#]\B!#]N71q!#]N_!#]F$!#]>$!#]6$!#]-$!#\~>8t!#\~:1T!#\~39tQ!#\Y1aO2Q!#\H,9wQ9xQ!#[V$!#[7$!#[#'!uR$!#[#vKf_fffJp+01Cf`fgfP!#[$'+01@!#[#r!s+$Y!s+$!%=f$[!s+$\!s+$]!s+$!%8U$_!s+$`!s+$a!s+$!$^,$c!sJ-d!s+$e!s+$!%-r$g!s+$!'j4$i!sz-j!s+$k!s+$l!s+$m!s+$n!s+$!#Y>%!s+$!'lW$!#W=$!#WN$s!s+$!'l`$!#Xn%!s+$v!s+$w!s+$x!s+$y!s+$z!s+$!#XI%!s+$|!s+$}!s+$~pB21!#\_$3!#X#/p!#WzE9~!&?:8O2S:CeQ!s&'!#DI+=Q8>!#DI'fEQ1XQ7rQ1@Q7sf>!$VJ&sO!#VWx!$\hx!#LU~!#LUt!&GbB!$gO%!&GbQ5hQ1_Q80Q!&GD1Z!#S/~!#S/hVO2!$RH%Q1@!zx%DeQ!s&'5j!zx%!&FW-g01g=S:E!s}&9!$Pg$6Q89Q8BO3S:FO3S:GeQ:GQ2YQ2c!$KL$:HQ:FO2Q1PQ:Hg01hIS:IQ11g01iVS:JQ4;Q3!&Fl$2!s/,4X!s8333Q2aQ3!$Qv,S:KQ3wQ1fQ62O1g01k8S:!'Oz'O1S:M!sF-Q:LQ4SO1!s93V!s92MQ2a!s4'!t:/Ng01lCS:O!#at,5!s+'5!s8-!s%2W!#b7-O1S:P!s71O1S:QQ65Q6hg01mUS:RQ!#dWHF!#dW2O2Q83O5O7Q!wR%SdQ:Sg01n5p,2fxQ11Q!w6%:KQ:N!tB%Q83!&DM&!t?DG!t?3S:TQ3x!#eq$Q:QQ4{Q:QO1S:Up,!'9a$oFS:Vg020`!w^$3!vF9!v27WO1S:!xt$62Q3~!#S'$!s4,!$QI&!s9->!s40?!s40@!s40A!s40B!s40C!s40D!s4+4P!s/'S!s/'\!sO,43!s]/44!s],IQ!$3=&1S:Y!sJ-6!sX07!s408!s409!s40:!s40;!s4+5~!s=-!vK04!v804!v804!v804!v804!v804!v8,4H!s=-E!sK0FO1Q2a!|L%3!s$aQ3wg021oS:Zg023;!%mL&@Q:YO4Q2aQ:ZO1O3S:[Q1<Q4U!tW&!%ts01!+ArR!s%k\!{:3!s$aS:\!$bt$!%w63!uX/!sK$1S:]O1S:^!sW8O!v1H!sc$!tU8_!s|8UQ13Q:]!sB71=!t@6!sm$!s|-`!s^6!#^X%!sB8>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=840!s=9!uE942!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9!xQ94!xQ94!xQ94!xQ94!xQ94!xQ94!xQ:E!s=9F!s=%!&$z+!s$c!t0$mQ6p!s/'t!s/'w!s/'z!s/'}!s/,2aQ6m!#5w$a!ss-2a!$m]%6mO2O1Q:a!sY$1Q86Q62O2S:bQ64!s4%Q8<!'gg+Q3wQ!sB0;Q4V!s=6:Q4S!s=69!sp-2aQ:b!#8p,9S:cQ5m!#E1%2YQ61g024GS:dQ2c!&cF$2S:eQ64Q!s9,Q!s[$O4S:f!#E7%eg025V!#@w+33!#@z%:OQ!#BD&Q!#B?$:T!#Ae%S:gQ!&dR&8Q:fO3dQ34Q2YQ1^Q:UO2f6f5f4f3f2Q56Q:HQ:F!s+$!#G0&!$$pSH!$$p@:hf0O3i341lpB0134f1Q:I!uK7gO7f0O6ONQ4wg026]Q5qQ1^O2S:iQ:iQ1Eg027IS:jQ:hg028TQ:cO1S:kf0!&b+%YQ5qO1S:lQ!%B?%29^S:mf0g02:kg02<9Q65g02=GO2Q:kO2O2Q4XO3S:nQ1!&ee%f2f1O2!&en&f!wr$oO3S:p!#XX,}S:q!t`%>PS:r!$u0':hQ:cO4g02?ZS:s!s>$3RNGg02@hS:tp,2fx!w$%!#E-%Q:VO5S:uQ!sC&f0!&d;%!u[$Ao!u[&vO2O1g02C7S:wQ:h!#Ej%2DD!sG&xO3!sq$O4!#Zs$i351R!w9$5O2Q4wQ!vd'Q:j!xTUI!xTByQ!wM,!v8$Q!v3/y!v3$Q!v--Q!ug7yQ!u]%Q:wQ:y!sb&!uN3!uI%!uG1!s~>!#HI$zg02EMS:{!${q'12fJ!#PB%g02FUQ1@!#FZ'2S:|!tD+Q!yd'Q:mf!vJ$:l!&ks&qQ5s!#5$$!s:,3Q1KO1S:}!sB98O1S:~!sB%2aQ:lO1S;0!vt&!zK&;1Q!z'0~S;!x?$62R'!uu$6O2f0!x<^K!x<A;3!x<?;3!x<H;3!x<-;3!x<:!u8[L!u8B4Q:kf!&m{%:lQ!~=/3!~=$:o!#dP&!~-%!u[34!u[@1!u['4!u[/4!u[8!ziI:zQ!z\-::O1Q!zC/;!{`'!xi&!vQVN!vQ@Q:kf3!vN86!vNG!t\TO!x/B5!wF@4!wF'5!wF/5!wF9!uI57!uIxP!uIB6!uI@5!uI'6!uI/6!uI6!ygX@!ygB!v?19!v?xS!v?B7!v?@8!v?'7!v?/7!v?7!tvbT!tvB8!tv@9!tv'8!tv/8!tv4!x5W8m!x5B!ul^V!~~B!ui><Q!'#:YW!w0B9!va/9!va5!t^:=!vU3p!vU1S;:!%EV'!si<!uIZX!uIB;Q:X!uI+;!uI&[!uID>!uI27U!uI1!}^%ef0O1Q;:g02GRS;<Q1Y!$=N$Y!'[7$!'&P$Yf2O1f1!#=x$!#y0$bf3!%A,$b!#;f$O3S;=!#yz-Q1b!#G?%!s/$0O2!sc&Yf3O1!sA$!$VJ&;>Q;=!sB&4O1!t$$!sB&g02H0f!%Jk$3f0n20!%>8&!%:D$000i372b!{:%7i382b1!s2$8!wu$LS;?Q!uM4;>pB1137!s+$8pB1!sO$@f0Q1]Q5pQ1]Q:QQ5sO3S;AQ:U!#tR%:QO!'vL&1bQ1]Q;A!uU$!sV$UO2O3dO4pB2133S;B!#5s&!su,g02HTS;C!s7%O2dO3Q:UO3S;DQ56!#N/$!s+$!x@/!x=%!#Jy$0!xl&VO5S;E!xY+@!xY212f[!#oE&!x`-i391b!v:$9f1Q;Af0O6!t:<Q;A!t;/F!t;+?!t;5Z!t;6Q;?Q!vp2W!vp&GQ:z!vp'W!vp3G!vp,z!vp2H!vp1WQ5sQ!vk&W!vk&zO3S;I!vk'z!vk3!u=-Bf0!u<2]!u</S;J!|6+!vO'G!vO4!sv-AQ;G!|}0W!v-1g02I7!#7eS12f^!v{8!#7l'fBQ3G!su;BQ:zQ!u@+Q:lQ;1!#=J+D!#=J6~Q;BQ;DQ3BQ1^Q;A!va4!z5,D!t{5_!t{6!v_%Q;HQ;I!s}'G!w`>E!w`4`!s|<f2Q:zf0O6!y:%Q:U!s3,f:O4O4i3:3Hms!s9$:!s?%!s2/i3;4__rc!s4$;!s{$:i3<4Hinv!s4$<!%Wn$n211100001012!#40%!sF$3i3=3Hfr!s3$=!sSE>2H!#Sk$>!sRC!xN&!sL&0!sL-12J000i3?1e!u-$?i3@5Hacc!u]%@i3A4Hac!uK%Ai3B4Hsok!s4$Bi3C3Hfb!s3$Ci3D3Hv!s3%Di3E5Hpin!sk%Ei3F4Hsc!$+R$Fi3G3Hs!sx%G!#?o<!#3G-4{g02IQ!,2R%!w}$!{N-!sD$K1O1!xZ2@!{U7!#SXAQ;C!s2%!~d%!sF/:}!sF,:}!sF6~!sF-~!sF%!#Sd1!#Sa1!#Au+ei3H3R7!$`s$!$`\$Hi3I4AmH'!s4$Ii3J3D48!s3$Ji3K3R!s3&K!s+%i3L4AmS!sT%Li3M4FpHs!t-$Mi3N3FpH!s3$Ni3O2W!s2%Oi3P2Z!s2%Pi3Q3Am!s3%Qi3R4Hhda!s4$Ri3S3Hhd!s3$Si3T3C48!s3$Ti3U2!s?&Uo").
Qed.
End ZH.
End FXG.
