(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* ASan inflate(), H2 (              ,           ): the record stores of OS / TIME / FLAGS (head = H <> 0), walks:
   - ios_t1: OS at +0x670, head->xflags := hold & 0xff (H + 16), head->os := hold >> 8 (H + 20), to +0x6c8;
   - itm_t1: TIME at +0x838, head->time := hold (H + 8), to +0x86c;
   - ifl_t1: FLAGS at +0x2120, head->text := bit 8 of hold (H + 0), to +0x2158.
   zlib 1.4 (                  , against mmap-port's t1/mg-asan14-inflate.dis and       's 1.4 InflGzOsA1 / TmA1 /
   FlA1): the three walks start at ios_X (+0x674) / itm_X (+0x82c) / ifl_O (+0x208c) and stop at ios_C (+0x6d0) /
   itm_C (+0x868) / ifl_C (+0x20cc). The head test reads frame 504 = (S + 56) >> 3 (the head cell's shadow; 1.3.1 had
   x1) through s1 = x9 = FA, the head through t2 = x7 = S + 56 (1.3.1: x31 = S + 48); SHB is s5 = x21 (1.3.1: x25),
   hold is s4 = x20 (1.3.1: x26). TIME and FLAGS load frame 384 = S + 16 (a3 = x13, a4 = x14) before the head test,
   as       's itm_t0 / ifl_t0, and say so in their posts. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzOsA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzTmA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzFlA1.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_InflGzRecW () := KReplay.lz_vm "#$;'C;9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr27LayoutA8amem_rngK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3C<!uTa3J6A;InflA_Tab1aBia_shadow_of_rangeC56Stdlib6ZArith6BinInt1Z3add!sC<>pow_pos_nonneg!sN<2lt!vo@1!s`>!ti>powI!s}+4Init5Logic4True00!s_<:pow!u%'4!sJ&9micromega9SatDivModCZ_div!sP&!uZC3div!stCmod!stJ6moduloK!uU=1I!vp?0!s`29Datatypes4list01I!ty5:ZM!s1';!t]%!z&$00I!srA0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!tg8!sp22K!v>A!t[F7!~G>N!t/>6option02!uCI3!tXE3!xz<8B!v|&!sH6!{k-CZ!sT$Checker_sound!}G82eq!}E/!vY3bool!}G?!sF$1I!t$;0!ttA=!tt0!sR6!|{&4f!{f5!t3%3and00!#<1cShadowA3SHB!srk9!#:D'C!u/76eq_ind!#;ecD6A9!t@%Sym=!#;`+divK!vO<!#:R<7div_pos!~gF3!#69?!t1=Bdiv_lt_upper_b!zX%!{wC5!#:Z<mul!u`,5Lists7ListDef6Forall02I9!w,T2E16SymEx28sideco!z#$!snac_denot!xcg6Segs6a8s6a_segs!thY9!th%Tac3mkEC!~E;3app!#='A2!tOc6NoVal!u>d2F0!v%dF0'K!yGi5!snY:!sn%Expr4e!#:{@3nat!sEC1!tTj1!v4j1K4ELinuxProcessSemantics5Riscv5Instr;branch_!sX'!#9x?2!uXj:!snj3!vHj!sna6region01!#4eYMemRel<cell_read_at!#:j78!#:j$_r!#A6H!#8i<6of_nat!sF<9mod_small!#?X9x00I45stdpp9bitvector;definitions2bv!#J2=!#CO&0C8!vOT8PropExec3rdnC!y]c2zw!sjeed!#F1C1C!}A:?!s<26BvBase=bytes_le_to_Z!#@Lp6sh0_r!#T`<7add_0!y|8!#@&27!y685False00!{'83!#=/i!uF,<sh_apart_sub!zo9or!#H'-!#@K81!#?[_9scs!#?\%!#;]a=!t^%_of_rev!|0_4getrK!}^D1!u$c7pins_ok!#LM<prod00I!#8Ch!#M==!t6$1!~0evv!v2c8vb_goalsI!#>q?!#A{c8f!t6&!x3drg!so$I!#;Pf!#I7`7flat_ok!#GN<snd!t0`6sok!t/@fst!#7XJ>Riscv!sE+8store_ok!wWc>symex_!su+!#744;ZifyClasses;rew_iff_rev!#5Z2Peano2le!#U}7!sk/5mkrel!#8g24Znat5Nat2Z6inj_leC!#3Z?;bv_unsigned!t?B7!u+&!sMB9and_morph!#AN8!un%fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!vjEapp!#Tj?3!#C#<to!#C#?3sub!#3@c!~O&!#3@V4LibA5ExecF6acc_in!ska<rng_acc_litZ!#Y'@mo!#@H<=mod_pos!#X<$!sMAneg!sM25!xV%PreOmega1Z;div_0_r_ext!sL>mod!sL'!#8;;:comparison!#n3=7!sL%eK!#`\?!#k?/3!#J&C5Psatz06!sOK4!#[l=3Pol!#t?>1Z!t_M2!u\N2!s{K5!sOK7!tLN!#?7Y7!|y%F7accs!#8_[!sl'8run_accs!#x8f:InflGzOsA16iosC_C!#3Tb4RVal!skc;entry_state!#=2;6length!vla<symexF!#kw$!#a^m7s6a_rom!#VN_9sym!u{%01!#Bm`s!vo$00K!slg!#]uj;I!v;j!#E<`3runC!#^_?7Prelude5bvmap!#FQ`reg!~b]!wO+_r!#hQe6reg!#=HX!#JO0changed!sndsr_pins!v9`5sr_i!#J2ainv_ok!z[V!#@W,7mstepsF!#]q`4mkst!uC`4s_pc!sh`9mem!#Ww^!w_+_log!v'V7CatExec6wbytes!#^~RZ_to_le_!sc$!$/,=N00!#L<@5bv_eq!sJA4BvWf!#~59x01!#=Hq5ios_X!s{wC".
Local Open Scope Z_scope.
(*            the zify flag line is #[local] (           , class A: new ports #[local] from the start). *)
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*               speed fix (proof only;      step 3 text-local,     ): LiaFastL ed.4 for every lia of this text (the ios_t1
   symexF run was 2.7 s u in b9r1). *)
(*           SPEED EDITION 2 (proof only, a SUPERSEDES of the placed         ): the ios_t1 symexF run (2.2-2.3 s u, which my
   ed.1 row called an ENGINE sentence) is not ONE engine call (the planner): open-split by            's              (    ), its
   six side assertions closed by their own sentences. Nothing outside the proofs changed (BODY SAME to be checked). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac rg HR r tac := let A := fresh "A" in symex_reg HR r as A; rewrite A; tac.
(*      (           ): text-local OPEN form of E1/SymEx2F.symexF, word for word except that its six side assertions are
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

Section Rec.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S hd hold : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H31 : getr R 7 = zw (S + 56).
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis C504 : cell s6a_segs M (FA + 504) 8 ((S + 56) / 2 ^ 3).
  Hypothesis C384 : cell s6a_segs M (FA + 384) 8 (S + 16).
  Hypothesis C48 : cell s6a_segs M (S + 56) 8 hd.
  Hypothesis Hhd : 0 < hd < 2 ^ 47.
  Hypothesis Hhda : hd mod 8 = 0.
  Hypothesis AmH : LayoutA.amem_rng hd 80.
  Hypothesis ZH : shz0 s6a_segs M hd 80.
  Hypothesis DSH : S + 7176 <= hd \/ hd + 80 <= S.
  Hypothesis WH : forall y : word, hd <= bv_unsigned y < hd + 80 -> M y <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpH : rng RNG hd 80.
  Hypothesis FpHs : rng RNG (hd / 2 ^ 3 + 2147450880) 10.

  Local Ltac pre :=
    unfold SHB in H25; pose proof AmS as AmS'; pose proof AmH as AmH';
    pose proof (ia_shadow_of_range (S + 56) ltac:(lia)) as R48;
    rewrite shadow_of_div in R48; unfold SHB in R48;
    assert (D48 : 0 <= (S + 56) / 2 ^ 3 < 2 ^ 45) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).

  (** +0x674 with head = hd: frame 504, the head cell's shadow, the head, the two stores' shadows, to +0x6d0 *)
  Lemma ios_t1 :
    exists R', mstepsF s6a_segs RNG (mkst R (zw ios_X) M s6a_rom)
                 (mkst R' (zw ios_C) (wbytes (wbytes M (zw (hd + 16)) (Z_to_le_bytes 4 (hold mod 2 ^ 8))) (zw (hd + 20))
                                             (Z_to_le_bytes 4 (hold / 2 ^ 8))) s6a_rom)
      /\ (forall q, reg_in q [11; 12; 13]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H31 H26 HFA HS HSa Hh AmS Zs C504 C48 Hhd Hhda AmH ZH WH FpF FpS FpSs FpH FpHs.
    ltac2:(KReplay.run1z (kr_t_InflGzRecW ()) [] "#+2^p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3p,3AmSg0000S10p,1Sg001AS11g001_S12Q!s%$g002DS13Q!s7'!s%-3Q13g002iS14O1O1S15O1S16!s2%7O1!s$%S18!s1,9O2!tI$HQ10p,2hdQ11!s|42Q!sw':O1S1;O1S1<!s7%=O1S1>O2g003NS1?g0051S1@p,1S!sq$7O1S1AO2S1Bg005NS1C!t1'!sz&D!s6$3!s6+EO2S1Fg0066S1Gg006RS1HQ1DO2S1Ig0070S1JQ1HQ1EO2Q1GQ1Hg007LS1KQ1D!s<$S1LO2S1MpB1000!s+%S1NQ!s^&!sq$Og007iS1Pg008ES1Q!sc%f1O3pB0000i202HapB0120S1RQ1OQ1P!si'!t-$S!t-+!sI$Tg008iS1U!ut%!sI$V!sW%p,1SO2S1WQ1S!s8%g009ZS1X!sR-YO2!u#1ZQ1CQ!v?,!s%%!wJ$[!vJ%\O1S1]O2S1^Q1I!tj']!v5'Q!v0&!sH$_!t+3`!uH'!up%]!up,!uj'a!uj1!sh/!sF$b!tn4!z'&cO1S1dO2S1e!tf-d!tf3!sH$f!tf3g!tf1d!tf5h!tf1f!tf3ig00:7S1j!zE+!{8/!y~&kO1S1lO1S1mO1S1nO2S1oQ1W!s|'nO2!wp+:hS1p!ss%!sN$qO2S1r!u,1s!v'-!t7%m!t7%tO1S1uO2S1v!v'-u!v'3!sH$w!v'3x!v'1u!v'5y!v'1w!v'3zQ1j!~9,!ug${O2S1|!zX'2h!wN$}!sh'{!uo'Q1p!s_&!sW$~O2S20!tm021Q1U!sJ&LO2S22Q1}!{I+Q1X!sB/3!uR224Q1UQ1B!sE&5!s['BO2S26!sl/!sK,7O2S28!sm19g00;HS2:i218__sat505pB2121i22!s8'6!s8$2i23!s8'7!s8$3i24!s8'8!s8$4i25!s8'9!s8$5i26!s8&10!s8$6i27!s8'1!s8$7i28!s8'2!s8$8i29!s8'3!s8$9i2:!s8'4!s8$:i2;!s8'!u&%;i2<!s8'!u&%<i2=!s8'!u&%=S2;Q1Pg00;dS2<g00<BS2=g00<bS2>O1g00=NS2?Q!s3'nS2@Q2<f1O2S2Ag00>LS2BQ2<!sE$>jS2Cg00?NS2D!s;'@9S2Eg00@XS2FQ2Fg00A8S2Gg00AXS2HQ!sQ&Q2EQ!sG$Q!sB$B<S2I!sB;`S2JQ!u#$CKS2KQ2<Q1HO2S2Lg00CnS2Mg00DUS2N!sA$4O2S2OO4g00E8S2PO7S2QQ!t,9Q!t$$Q2OQ!sk$EXS2R!s7$!t4%DO2S2Sg00F;S2TQ1\O1O3O4Q!s{%UO7S2Vg00FYS2WQ2FO1Q!uX9!tLBLg00G;S2Xg00GbS2Y!tb'!tT%AO2S2ZO3S2[!tJ+\!syB[Q2MQ!uB&SQ2T!#>&'Q15O1S2]O1S2^O1S2_O1O3S2`!t%&O7O8g00HE!t+,GO2S2ag00Hgf0f2g00IYS2bg00J3S2cg00JSS2dO2S2eg00K3S2fQ!s>$KMf0f2O2Q2dO3dg00L9!x+%f!vf$S2gi2>4__ff!z`$>i2?8__varmap!s8$?i2@5__wit!s5$@i2A4__x1pB012A!y'%LXS2h!#5l$f0O2S2iQ1Gf0Q1_O2S2jO2S2kQ2h!~v'@f1!vq&lO2S2mQ1GQ2l!#6N&1Q!v/$2S2nO2!#5k/Af0p,1Sp,2HSO2i2B7__arith!th$Bi2C;liafast_de!u4%CO2!tG%g00M3S2og00N?S2pQ1BO1S2q!#7t$2q!tL,!#8S$2]O1O1S2rO1S2sO2S2tO2O2g00OQS2u!xD$q!s+$!uM$2of0!sq$f0Q!sP%i2D1z!vC$DS2vf0Q1@Q27!#:s3!s%D3!s%B!yY%w!#DI&!s$KS2x!s,%yO2S2zg00OmS2{!v5$O6!uL+Q2z!v@&z!uN$S2|!u{$QIS2}Q28!sA$7!v[-!#EM$!#@u$2~O1S30O2S31O2S3!s_$d!#8c$Q2;Q1Pp-0!vb$=Q2>O1Q!#5O%Q2AQ!#5;%Q2C!|r9!~C:Qg00RE!sB7f3O6S33O7S34Q!#32'\O8Q2aQ2g!{d%!{X%!{O%!{G%i2E4__p!{U%E!t~'hQ2if!uJ$5Q2m!za/!s+$Ef0Q1G!#?^$_O2!zs,3S3!#8j$B!z\%S37Q2:Q1P!uy3g00RiS38!u=&!v''!#4r@!#3w3!#Hk&O3S39!#3d%!ue;Q1Mf0!|W'F7!|W&!s7$FS3:O4g00SG!x'&31Q3:!x1y33Q2UO7S3;!wl,!#6fCg00T3S3<Q2<Q39!u{02~!uv%=!#9,'!xaC!xY2f1Q2jO2S3>!#4V$g00TVS3?!u~%!#4Q2!xn-!#J]'!xn0@!xn/O5O4!yd$8Q32O2S3AQ1?Q1@!#B]%nO2S3B!w-%!w'ZVQ!#;^`Q2XQ!#;T2!te$CO3S3D!#;T&3E!soA3D!z[$!#;%-!wKA!t@$!#9'3!tH$FO2S3GQ1GQ3FQ!#8s82hdp,3HhdO2S3H!w802!#52,pQ3BO1S3I!#5:$3I!#7b%!wK01Q1<O1S3JO2S3K!wS~!wSX!te%LO3S3M!wS+N!wSBM!wSg!tH%OO2S3P!v\$O!wS6Q!wDAKO1S3Q!wD&Q!wD'!#<M$3IQ2vf1Q1@Q1XQ3!#Jh%3RQ2yO2S3SQ2{!x,$!#:L-3S!sr&S!#:L$3T!su,Q!su0K!su&U!su&V!su$K!su2V!su&V!su&WO2g00U3S3Xg00UTS3Yg00V\S3Zg00WbS3[p,1Mg00Y6p,1Rg00Z:!#AZ$ZWS3\Q2<p,2FAQ!s1$Q1B!s/&27Q!sC'hd!s1'4hold!y}$<O1O3!s$'S3]g00[7S3^O3g00\>S3_g00]AS3`O4S3aO3S3bg00^ES3cg00_MS3dg00`US3eQ!s%~eg00a4S3fO1O1S3gO1S3hO1S3iO1S3jO1S3kO1S3lO1S3mO1S3nO1S3oO1S3pO1S3qO1S3rO1S3sO1S3tO1S3uO1S3vO1S3wO1S3xO1S3yO1S3zO1S3{O1S3|O1S3}O1S3~O1S40O1S41O1S42O1S43O1S44O1S45O1S46O1S4!#Bg0!#Au+S48Q3mQ3d!uI&!sT%9O1S4:O1S4;O4S4<Q3\Q3YQ3cQ4;Q2y!sR$fO1g00aSS4=Q1HO1O4S4>!sO%g00b[S4?Q2dg00ccS4@Q!sL&Q!sT-A!s},3dQ!tC%BQ1H!t_,!tR%CO1S4DO4S4E!sX&4?g00dUS4FQ4@Q4D!s|/G!s|+g00e5S4Hg00f=S4I!sO'nO1O2!#_e$4J!uE-!sl/K!t8'A!uI+gEg00hMS4LQ4HQ!su+3JO1O2S4M!sx&NQ2y!#DH%!#EI%4OO3S4PQ4LQ4DQ1n!#G:0!#b/'4QO1S4RO1S4SO1S4TO3S4UO2S4V!wF-N!u#:W!u#,2=Q3YO1O3S4XO3S4YO3S4ZO3S4[O3S4\O3S4]O3S4^O3S4_O3S4`g00iSS4aQ!~/%!#8\$FAQ48O2S4bQ3mQ27Q27p,4C504g00j]S4c!~&&2<Q2f!s2%f0O3!#I|$!#90H!#S&@g00k;S4dQ2O!#CUA!#7_$S4e!t[+f0!tZ%1!s>$ff0Q27O1!#7D-Q1p!#IC+3?Q1{g00kbS4gQ!}d$4hO2O2S4iO2g00lBS4jQ27Q4i!#;[_!#;PVK!s+$yO2S4k!#;[/4kO3S4l!#;P&4m!soA4l!#GZ22r!y@%n!si+oO7!#=Mf!ww'S4p!#XXE!#I>0tO1S4qO3S4r!sl+sO7S4t!#=PG!#:m$yQ1@f0!vT&uO2S4vQ1GQ4u!#:z$4w!#=3'1Hf!}y$xQ1Gf1Q1wO2S4!s]$z!#BG0Q27f7O2!#=x/3O6O8g00leS4{Q2?g00m?S4|!u?$l!#6d&}Q4}Q2hQ2fg00mbS4~Q4}O1S50g00nDS51Q!#<9'oDS52Q1@g010HS53Q3aQ47O2S54!}F%55O1S56Q3mO4g011LQ4}f0O2S57O3!{c%g011nS58f0O1Q!si&;O2S59O3O2i2G2bs!vP$GO2eQ3Z!~V'3aQ4<O4eQ3XQ3YQ3bQ4>Q4_g012kS5:!sM&!#OP$9Q1Bp,2Zs!#M/a!#QV,4p!#KsHS5;!t=&35Q4x!#KW4S5<Q!#Q10!#Q-8Q!#Q%V!#J4$9O2S5=!#PtC!#jY$9O2!#P|&!s+$F!vRc!#P<J!#3/&5=O3S5>Q2XQ!~J+!#P#O3>!|9$@f1!uD$!|S$!w>5Q!#OV0!#6#H!#3kVOQ2XQ!#b|+5?!#b|F5>!#Iy'!#3MIf0!#3L$1AO2S5@O2S5AQ1GQ5@!s>&!xt$B!#I}%!#`A'!#9^0O:Q4{Q!~b-Q50Q!~P+Q!~K$Q59!#4Y$5CO1S5D!#=z&O4Q!~4,Q!~/1!#><%2S5EO3S5FO2!~1;>!~11AQ4^Q2bQ!#iM%!t''EQ5EO3!sb3AO4eS5G!se-EQ4]Q!#>;$1BQ2<!uTBf1O1Q3m!u@7!#r3$3!u/,!#>y%!#?o,BQ3m!#R?%!#RD$C48!tK%!#J[$2!#>,%!s4$!#?d34eQ4f!#S$%!#>;3!sg%4iO2Q4!#t%%!#=ra!#RO+!#:IIkQ!#9Z0!#PN23O6O8Q1@Q1B!#n@$5Hg014@!#fM$5IO6!yqG!yE%BO2S5J!sm&KO1S5L!w]:!sX'DO2S5M!wf/!y33E!yo1GQ4\!#8\kg014aS5N!~|X4dQ2L!~L'6!#5@P5!#Do%1Q1HO3g015ES5O!#ws-!#d&52hd!#ln$5P!#Z--3S5Q!x@/g015bS5R!w6'M!}&$O1!vw3G!vw1KQ4[Q!#<n,!t<$>Q3Bp,2ZH!zr&5;Q5<Q!t>1S5S!#;@s>O2S5T!#;@I>!#;@2S5U!#;C~!#;C7TO3S5V!#;Ch!ut$W!#;F9!#d7+2hdO2!xx2X!w`1Y!#;e~2XQ!#c5+5Z!#c5F5V!#;e[nO2S5[O2S5\Q1GQ5[!s>&!vK$]!#;e0!#713!#;fH!#4A$JO2S5^!#;q%_O1S5`!#;q2!#;O>K!#;O3ZQ!#:z/VQ4Yg016;!|r'!|z,KQ3B!#dU'4TO2S5af7f7!x4~!x4$!#cn'5b!#cnF!x4]3!v{$cO2S5d!x4$cQ!x&DS5e!uvH5Z!t[E5\!t7>!#VMe!#gp0!x0%fO3S5gQ2X!vV,!twE!~j%0!si$!vA$!{C?<g017!$;e$!{++NO2S5hQ4OO2S5i!s?$M!|S&j!$4D%!s9$!tr%k!s4$h!{[&lO2!{>5V!{>1WQ4X!#8}6K!#8}$5SQ5UQ5YQ5e!}2E5lO1S5m!|tOW!|t3!#]%%Q5Gg0180S5n!sB%O2O6!s$5g018QS5o!sy-!#]s%<Q4`O3O4S5peQ5pg019!t4'!#`>0Q!#^O+V!sA4!#`k'!#ab&!#b7+!sJ+>!tA,!#_6'!s$5S5qf0O4Q!tz05qO4S5reQ5rQ2}Q2fQ4|Q4qO1S5sg01:fS5t!#jK$1;gS5uQ2T!$@|$5v!$#9&kO1O1S5wQ2:O3O2S5xQ52p,2FAO1O3!wo'sQ!so%Q5uQ!sb,;!sb%y!sb+zQ52Q2yO1O3S5{!sc>5O1S5|!s^+}Q52!$%V$3S5~!s^:3J!sV'60!tr$4hold!sZ$61Q1PO2S62O2S63O2p,2H9Q2}Q5{Q63p,3H25!s5$~Q62p,3H31Q2}Q!s^$!sD$6Q2:O4!s$%!tN-x!zU$4!v%2!u]$!#M0'2yO1S64O2!sL2!uK$5J!s<1!u1$!sb&!#hH%CO1S65O1S66!sj&1PO2!s$%S67eQ67eg01<JQ3a!v,$3\g01=RS68!#Yu$>2S69O2S6:g01?:S6;Q2<Q69Q5wQ47O4Q3\Q6:Q!s=,yQ64!s=6|Q4B!s=53JQ66O4Q2=Q6:!zZ,S6<O3S6=eQ6=!z:$!#]v%!yQ%2S6>!#F&$FAQ1fO2S6?!#^C$2hQ26Q1!$$}$!$27,4SO1S6@O1S6!se$BO2S6CO2S6DQ2hQ3A!sc&1}Q5!xY$E!s7'!tD%!x{%2S6F!tF$!#r@$1wO2S6GO2S6H!y8&IO2S6JO2S6KO2!xr$>Q6?!#FU-f0Q6?!u0$p,3HFAO3S6L!#8n4!$&|v!#cCQcO!$<`,6MO7S6N!#F-'6M!$&lT!$8i$f!z8%O!#c&%f!#ETAFA!|~$!vM/P!#:5/4!w,$DQ6K!y?$6Q6CQ37!#Hh~!#Hh-!$>'36@!vU-!#HjSGQ2lQ6B!#]$E!un%3AQ6J!un$8Q32!yQy4mQ33O7S6Q!#ceS!$65+4vf1O2S6R!#cl7f0Q2|Q27f:O3!{r~!{rP3!#dA&S6S!#m`,6S!{_Z!$39$!{\%31!{\:28Q27f9!u|1!{I&EQ6IQ2}!#4R$Q5S!{InU!zgUf1!$V^2!zf'!#P+0!u3&HQ1P!s/$FQ6G!zfzp!zf$!zc^!#pQ$0O2S6Tf1O2!zj;6!#8Q&p,2Hh!zq~!zq/4s!uR/s!#6}Zw!zD$4y!uO9F!uO=O4!#@S,!#@U%!vQ&g01?ZS6UQ3aQ46O2S6!$0N%6V!#8>%!sT/Q!sO&9O2S6W!sO&WQ6B!sO;:O2S6X!sO&X!|W'!sO6CO2S6Y!sO&Y!z^$!sO865O2S6Z!sO&Z!v3'!#AO+O2S6[eQ6[eg01@^!#I/%68g01AgS6\Q2<O2S6]Q6;Q!s4$Q46Q1f!#@m%!s=/9Q6B!s=6:Q31!s=6CQ1_!s=565Q1w!#AZ%]O1S6^!#I/,6_O2S6`eQ6`!#^^$eQ1Peg01BF!ua$^O2S6aeQ6aQ2}g01COS6b!#I[,6;g01DWS6cQ2cQ4LQ47Q48!$'a0t!#xL%6dO1S6eO3S6fQ4FO4S6gO4S6!w#$!s|2Q!sw,;Q2yQ4OO3S6i!s]&jO4S6k!s]AB!$]s%3S6l!s]&mO4S6n!s]AJ!t<,o!s]&pO4S6q!s]>U!sO&rO4S6s!sO>P!sO&tO4S6u!tWADQ1nQ3JO3S6vQ2dO4S6wO4S6x!s]C3JQ4TO3S6y!s]&zO4S6{!#E9%|O2S6}O2S6~O2S70O2S71O2S7!{R$!$aK&4b!#T,&!#GL$6eO2!{N$!#iLk!#e>D!$@B348O2O3S7!#AUX!$bN'@f1!sq%!#9t6!#Gso!#Fo,!#Z0N6eO2O3Q2XQ!$'~'!uaP6O!#e|'!w~+!ua7!#G/3!#5=&55!#Ys+4!sj,O2eg01E]S74!z5$fO2eQ2cp-0g01FbS75!zF&6gO3g01G?S76!zf,g01HCS77!sK-S78O4Q!su%78O2n010!s#$20101eQ6heQ2}Q6kQ7!z[-!$VZ$J!$Xh%4O!zYi!#Ev,!zYF!$32'!$'/I79!wc'R!zF/2y!zF9S7:!#FS'<!#>`~!#>`-!$4`/!#axNO!znZS7;!#?H-4w!xF'f1!xE,!v;7<f0Q!$4J$!xz$!vC5!{40C!{4,9!s~,O2e!z8&6i!{/+Q!{&,jO3Q!z}/Q!zx,jO3S7=!zx,=!zx6k!zx%nQ71!#~b/2hQ6T!t]&1B!$q4%wO2S7>!#~5'!#Q?$7>!#Q?~!#Q?1!x@%[!#u1&{O2S7?O3S7@!#46\!#s4&Q2l!u^,!#QPF5HQ5I!$Mg'1HQ5K!x1,J!sr,!x1-l!x17m!x1=mO3S7A!x1,A!x16n!x1%qQ70!#4'+!$P9$!tY$3R!#4'2Q79Q!}p$3TQ3Rf8!}p7Q7;Q!{#-!sv$!sR5!{#0_!ut,^!{#8o!ut7p!ut=pO3S7B!ut,B!ut6q!ut%sQ6~!ut-BO2S7CQ1JQ5a!zv&D!#>Rl3E!#=jR3G!#PQ6!#~907E!|T~!|T/!#pO$!$BK+7F!#|LZ4T!~u+G!#S&G!yB+jO2S7H!wg$k!sh&I!y@,4U!y@7r!y@=rO3S7J!y@,J!y@6s!y@%uQ6}!y@-V!|6,U!|6=WQ3Uf7!|6GVO2!sR6!ur0l!tA%5i!|-24P!ul7t!ul=tO3S7K!ul,K!ul6u!ul%xQ6|Q!#h1$!{~%3K!tL&!tg'n!#yG$7LQ!$v[%1H`S7M!tG'52!$b+$7NQ3iO4Q2dO3S7O!vI+!#=|X!$aiC!$ePCM!#8G0!$`{M3G!u~$O!u~&!z~/!$7>1Q2}Q7LQ7O!$0jf3CQ2XQ3!$4\&!t|;Q7L!$0W0g01I`S7P!xx+BQ3iQ!#3;~!#3;/!#<i$3D!#<i&1Q1kO1S7QO2S7RO3S7S!#<qe3FQ7Q!#<q<!#3W0!wT%g01Jog01KZS7T!$Xz'3i!~6&1Q14O1!s|$S7Ug01L4S7V!#Vr%7TQ4gQ1Jg01LY!sb+!sZ'!$Ai%!s4%O2!w5$Q!s<&!sv%WO<!x{a!vk,!t1$S7XQ2XQ7R!y3DU!y3'S7YO!%1'$FS7ZQ5s!~-&3Bg01M;S7[Q4qf0O2S7\O2Q1GQ7\!w0$BQ4gQ3iO1S7]O2S7^!{k$,2WHf1g01MeS7_!sr+Q!sm%!tq$`O2S7a!sp$`Q7^O2S7b!#3M$!s<+!t-%7Q!#\T%7cg01NLS7dQ7aQ7b!sO32<f0i2H1x!y'$HQ7QO1S7eO2S7fO2g01O5S7gQ7aO1Q7V!vV$<Q1G!s^$!sY&!s4$!w_$gQ1Gf1f0O2O1i2I1y!sH$I!sN%S7h!u+$`!x5'!uC$iQ7^Q7fg01OSS7j!sp&!s%/1@!t;/!s19!sJ$!s%$b!#yJ$P9!s7%g01P\Q1@!td&4O2i2J1m!s]$Ji2K1n!s1$KS7k!~4$B!tk&3BO2Q7]Q7eg01Q@!zr&!s%%4gQ4g!tW:6\!sg&4gf0O1!#H~%H!z~&7WO<S7lOBO<O6f0O4Q7cQ1U!$nA'7mQ7C!%:E+3R!}@-000S7nQ1FQ1NQ1RQ1T!%>\%6AO2S7o!%>G+6AO!%>G&!#rG/!sh$p!%></6A!%><37q!%></!#s110S7r!tF&3!{?$s!tF,30!tF+!#n=/!tF$t!tF030!tF5u!tF0!#o#10S7v!tF&2sO2S7w!tF,2s!tF+!$>i/!tF$!%@|02s!tF5!%@|0!$?S10S7zQ1eQ1gQ1hQ1iQ1^Q1`Q1aQ1bQ1VQ1ZQ1oQ1sQ1vQ1xQ1yQ1zQ1|Q21Q22Q24Q25Q29!xR$!$rv%7{!uX'KO2S7|!x]-U!u33}!z3'!#5>0g01QeS7~!sA$!|+$2O2f!#5U'O4S80!#U;Y!#<,@DQ2XQ!%<8%!%Fu%2S81!#60'!sc?81Q2MQ7S!#>l'!#?eB!#v@CXQ!tIP!$=D,S82!#;jBi2L4__x!}v%L!wN'hQ1JQ5[f1O!#vf%1@Q5[!#:0$83!#CY+f1f!#w1%2Q5WO2O2S84!#<C3Lf0!#8'%H!$F?%fFO3S85!#<X,!$;$$!$d7$!#FU$!#9h$!sJ%!$_^$!%CI$!%EA$!%E5$:!s+$;!s+$<!s+$=i2M!%Cy&!sP%Mi2N!s8'!s\%Ni2O!s8&2!#;%$Oi2P!s8'!tX%Pi2Q!s8'!td%Qi2R!s8'!tp%Ri2S!s8'!t|%Si2T!s8'!u0%Ti2U3Hx!t5%UO2i2V2H!#9{$V!#62$O8!#rd,!#Kv$!$=A$3JO2S86!#Gj,!#G_&Q!#GZ/5jO1S87g01RCS88g01RcS89Q3JQ1nO2O1!#Gq%!#I~%!#I^-6vO4!#J,4w!#J,<wO3S8:!#J,'8:!#J,5x!#J,${!#zG%2hQ7|Q7D!#I}'!#k\$2S8;!uD73KO1S8<!#Ix,8=!#Ix~Q2GQ3NQ7F!#INOPQ7G!#IFC8;Q8=!#IFgLQ2XQ5f!#C9B8;!$g91!#IA,KQ3i!#WEmN!#WESP!#H;6!#WE/!#K,~!#K,4MQ7RO3S8>!#JrfO!#JrN!#Gj/KQ!#G[1KQ7]O2S8?!#GS,Q!#GN+K!#E#$8@!#F]%8?O2S8A!|l%!s<+!so&!#GD&8BQ7dQ8@Q8A!sJ4eO2S8CO2Q7gQ8@!#F}?!#FX'7iQ8?Q8CQ!#FH^7k!zT$K!#Ea&K!#Ea&Q!#Di/8BQ7mQ!#DA17oQ7pQ7qQ7rQ7sQ7tQ7uQ7vQ7wQ7xQ7yQ!#@]g7{Q!#@&:Q!#?ayM!#>-S8>!#?Q4!#>6D!#>-6c!#>-0c!#>-%DO2O2Q!#=n6Q!#=Yx!s+$M!s+$N!s+$O!s+$!#wK$!#38$R!s+$S!s+$T!s+$U!#KJ%!#<D6!#EN$86O2Q7I!|8&!#9s786O1S8EQ88Q89Q4TQ3J!#</Ay!#</6z!#</<zO3S8F!#</+F!#</5{e!$2?/!s$%g01S@!sy-3\Q68!s|%O2S8GQ6gQ3\Q8GQ6j!s/'m!s/'p!s/'r!s/'t!s/'w!s/'zQ2=Q8G!$QM4S8HO4S8IeQ8IQ3X!tE$8Q69Q2<O2S8JQ6\O2S8KQ8KQ68Q!s7$p-0f0!sM+p-0f1g01TIS8Lp,3RNGQ6;Q5sQ6\!$_s-f1O2!#S\$f!#Qz%W1si2X1kn200112I00012112W12Xi2Y1a!s?&Y!s?'I12K!xp$YS8MQ6;!t]%Q6;!tX%!$0c$O4Q3mO4S8N!us$K!sN7;Q2yO4!$WJ+S8O!sS=BQ1H!s{+P!sN=J!s{4Q!sS=DQ1nO4Q3iO4S8R!sN=N!s{4S!s{?3J!s{+T!xa$KO1S8UO3S8VO3S8WO3S8XO3S8YO3S8ZO3S8[g01UNS8\!x'%!$OV%!$4H-=!%=V'8]Q!%7E$4hp,3FpF!#V$&hO2S8^!#AFf!#]Y%?!#AFB!#`',1{!$mL38_!#E+H!#Nu[!$0m'!#?vF73Q7?!#~z$!$#;18]O2!$L7+!$eYR48O2S8`!#nA'8`!#y+%@f0!t%%!$ee0FA!$ji3!}j6!%2I$O2S8aeQ!s&'3XQ8KQ8MQ8OQ8ZQ!yD'Q1@Q1YQ2yO2!wU$8O1S8bQ2z!%>t+g!z|+1S8cp,4FpSs!yN&8cO2S8d!yNnX!yNO!#df&!yS3eg01VYS8f!%y}+8gQ!$w,'1LQ1HO3S8hO1S8i!s<%!sQ%@Q!%Wa$1YO2Q!%us&!sf$jO2O3!#Xc%8kg01W:S8l!sG-mQ1M!#:o,j!#Dg$8j!sE$!#EQ&S8ng01WaS8o!sa-pQ1G!td&2S8q!sl$!s7$!sl%J!sl$H!sl/rg01XHS8s!sl-tQ8h!uX'Y!uX$!sT'ug01XnS8v!sT-w!sT,8jp,1S!sU,x!y%$<Q8j!s+$f!%tW'8yQ!vM'!s:$!vL'27!vL$!sN,z!vK/{Q8l!sA,|!vE1!%do%8z!vE2}Q8o!s[,~Q!v40!$5p%8z!v4190Q8s!s[+91!uX,27!v-/92Q8v!sN,3!v$-zQ1B!sN,4!%F,%8z!v#&!#_#&95!v#,3K!v#,3U!v#%!sN+6!v#-97Q8l!sA,8!v#096!v#%96!v#199Q8o!s[,:!v#0!s[%J!s[$!v#0;Q8s!s[,<!uW,3U!v#0=Q8v!sN,>!sN,96Q3K!sN,?Q3U!s=&!v#&!v['@!v#-!y$-3R!v#&!sN'A!v#/B!v#$!sA'C!v#1!#g`%9A!v#2D!v#$!s['E!v#1A!v#&A!v#2F!v#$!s['G!v#-R!v#0H!v#$!sN'I!v#-AQ3!y$-JQ3R!s=&!v#$!$p{%!s\$K!v%+!s<&!|,+3!#3S%!sR,L!v,/MQ8l!sC/N!v/1L!v/&L!v/2OQ8o!s]/P!v11L!v1&L!v12QQ8s!s]/R!|5-3!v30SQ8v!sP/T!v5-L!$uS$!sR+UQ23!s?%!v70{O2S9V!#6y,{!#6y$9WO1!vJ6{!&&;+!s`$XO2Q1~!vJ/Y!vJ,!sH$ZQ!%,P%!s4$[Q2hQ2!$dF$~!s:$!un,\!vM,!sR$]!sL$!t^$2!vU'{!t<$!w?$~!vU2^!vU,!se$_Q9W!v''X!vU0`!vU,!sP$a!sP,1~!vU2bQ9X!s?%!vU'!&0\&9c!vT-n!vT&d!vT,!#:L+nQ!&6-&!s^$eO2Q1q!vR/fQ!#:G&!sG$g!vQ'!s4$!#NC$r!s:$q!#bs$!uj+iQ!#:E&!sQ$j!sK$n!vP0n!t:$!vP$q!vP2kQ!#:=&!sd$lQ9d!vO'e!vO0mQ!#:8&!sO$n!sO,1q!#:8/9oQ9e!s>%!yP%HhQ6HQ2h!$^p&!|B%@f]!$|+$9pQ1@fV!s3&qO2S9r!#BI%9q!#@K$9s!s4$pQ8b!#BM$f0!ss%f:Q2bg01YTS9tg01Z:S9u!vU'O2Q9heO1S9v!}_+f5!}^$f5!sH&S9wfBQ2bQ9tQ!s`&!zN$Q9[!s`$x!s`,=!s`%=!sH&S9yfJ!s`1!~W$Q1MeS9zO1S9{!sc,!&>,$fE!sK&S9|fRQ!sL%!$rq+fM!sL%M!sL+~fZ!sL%:0!sL,U!sL%U!sL':1fb!sL&!%R],!&<8$f]!sL+3fj!sL&!$4V+f!zF$Gfe!sL+5!#[ll!#[`,!#]y42<Q3\Q2>g01Z[S:6g01[GS:7!#|y$\0S:!$w[%\Y!s-%]:!#sN&:9g01]XS::!sl$mO2S:;O3S:<Q!sf$Q!s?&kO2S:=!s:1jO2S:>Q!t'$Q:9!s='!#Gb%2S:?O3S:@!#Tf$g01^AS:AQ!te'^mS:B!s1%_V!{I${O2S:C!sm'fO2S:DO3S:E!tE1nO2S:F!s:'>!s/'!tT2hO2S:GO3!sb1gO2S:HQ!tG$Q:CQ:?O3O3S:I!#V]&g01`?S:J!x/%K!vv%Q:6!sm'!v5+G!s/'HQ!uY'S:LQ!uW'Q!u+,!ty+;!ty4=O3S:MQ!tM,Q!tH%!#Jw&!s|%N!#J~'!#yt$!#yz-3O2f2!s805O2S:Of7!#z7+O4f!sa1!sU/7O2!sR/S:Pf4!s5,f7!sS06O2S:Q!t&1O4!#bYC!s=9!%F8V3C!%F81!#k'I!#|+$!{'$R!sh$!#k<$!|I%C!sF'3!%]$$2O3!s8':O2S:S!$w_/!t>'!#e=l!$^S%!t@%[O2S:T!#TYG:TQ2MQ!&'P'O7S:U!tnD!wRn9!wR2S:V!#oZN:RQ2ZO3!wU49Q81O3Q:TO3S:W!w@~!w@2;O2S:X!w@IX!w@4Y!w@Z!vRK!zv69Q2OO3Q:XO3S:Z!vGM!t5@S!xC0!$+]_4l!#\-+81!%kR$:!%]%':\!y;H[Q7!uV$]!sr,4l!#\z&b!#\z/O8!s$,!#n-Fi2Z4__x!%X`$Zi2[4__x4!s4$[i2\4__x5!s4$\i2]4__x6!s4$]i2^4__x7!s4$^Q!#<~79dQ!%Rq&!#C`$f3!#F<'f7O2f4!#F-+!#?$+!#Rq$f!#Rp&S:^Q8h!so+S:_!#DT&@f5Q1AO2!#N1'f4O2f8O2S:`!s}57!s}%7!s}+aQ!sq'f7!si,5O2f9!#Gm,:b!sJ&8!#H[$:c!#EF+6!#E9$:dQ1@f7!s3&eO2S:f!#EF%:e!$C,,:g!s9$d!#EK'!t1%!s+D!#r;'!s+$Z!s+$[!s+$!%G2$]!s+$^f0fLfnfufKp,1SfofvfQf@ftf?f{p,3HSaO=!#^o,!#rzqi2_2H!#_w$_i2`2H!sn%`i2a3H!&O}%ai2b3H!&O0%bi2c3H!tU&ci2d3H!t8&di2e3H3!t]%ei2f3H39!y~$fi2g3H38!s3$g!$AP$n20!#qd$1012!s/$0!tU%Yi2h2r!tU%hi2i2q!s2%ii2j3H3!uR%ji2k3H!%lt%ki2l3H3!sM%l!tM'm3H3!v?%mi2n2r!tf%ni2o2q!s2%oi2p3H3!vj%pi2q3H3!tR%qi2r3H!vZ&r!uT's3H!vy&si2t2r!t+%ti2u2q!s2%ui2v3H!wX&vi2w3H!wk&wi2x3H!w~&x!s+$ci2y3H!$5N%yi2z2r!sE%zi2{2q!s2%{i2|3H!$6,%|i2}3H!$6L%}i2~3H!&ST%~!s+$bi303H!&T3$30i312r!wn$31i322q!s2%2i333H!&Tj$33i343H!&U1$34i353H!&UP$!vl&ai363H!&V/$36i372r!s2%7i382q!s2%8i392H!td$39i3:2H!tc$3:i3;2H!wj$3!z9%`i3<2H!tI%<i3=1!vz$3=i3>1q!s1$>i3?2H!t^%?i3@2H!t]%@i3A2H!u8%A!sr$_i3B1H!s7$B!#jy8!%k/,O2S:heQ!s&'!#j~+PQ8Y!$j&/!#vU6f0!%i\%O!$j+&!#qv+1!%v+%!#q^,SQ8^Q!#oz`!%oZB!$iy$!%oZR5A!#56%5@!#ny$!%oDE!$in&!v66L!#ny&:ieQ!s&'!vy,QQ8X!#ny/23!#6j%jQ11Q1;O1S:kQ3S!#n|'!#no%HsQ8dQ8eQ9KQ9MQ9NQ9OQ9PQ9QQ9RQ9SQ9TQ!#]Y19@Q9BQ9CQ9DQ9EQ9FQ9GQ9HQ9IQ!#a<2yQ8{Q8|Q8}Q8~Q90Q91Q92Q93Q!#gh195Q97Q98Q99Q9:Q9;Q9<Q9=Q9>Q!#e92gQ8kQ8mQ8nQ8pQ8rQ8tQ8uQ8wQ!#ke19VQ9YQ9ZQ9\Q9]Q9^Q9_Q9`Q9aQ!#\L19cQ9fQ9gQ9iQ9jQ9kQ9lQ9mQ9nQ!#YOE!#Y0$!#X}':k!#:X$S:l!#Y$&Q9vQ9wQ9xQ9yQ9{Q9|Q9}Q9~Q:0Q:1Q:2Q:3Q:4Q!#U_~!#U_2!#P<9!s+%:P!#Nz-!#PG':Of3!#P=7!s:&!#Ol':Q!#P'-O4O4S:m!#Oe~!#Oe17?!#Oe]4QO2S:n!#Gm27?!#Iw&m!#O`-5O2S:o!#O`,S:p!#H$B!#N=[!#MOQnQ3C!#MO$!#M6M!#Kh~!#Kh$!vy$!#KOko!#KOO!#JlB!#J^7!~1$!#J^2S:q!#JaL!#JY$!#JQ$!#JI$!#JA$!#J9?W!#J9;{!#J92S:rQ:^Q!#Io1nO2Q!#I^,:aQ:bQ!#Hl$!#HM$!#H='!#4c&!#H'4S:s!#H@aSfnfufRp,2hdfofvfX!#HA+4HhdaO=S:t!#;Q,!$<Av_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!#Gg$!#G`H!s+$!&g$$i!s+$j!s+$k!s+$!#G?%!s+$m!s+$n!s+$o!s+$!&gI$q!s+$r!tN-s!s+$!v$%u!s+$v!s+$w!s+$!#FG%!s+$y!s+$z!s+${!s+$|!s+$}!s+$!#Ew%pB21!#H2$3!#Ed%!s+$!#EV%!s+$!#EO%!s2$!#Dj$!#D|$!#E6%!s+$!vv$!#E&&!s2$!v|$3!v|$3!{X$3!{X$!%'M$!#D`&!s2$!#D[9`!#D[0ueQ!s&'!#@`+RQ8W!#D%,!%k@&!$qR$]p,3FpH!$h:&]O2S:v!$0:%7!wa%FS:w!#DD_!%x9A!$qL$!%s'R5\Q1JQ83Q!%wsF!vX587Q3i!vS%xeQ!s&'!vS,SQ8V!#D5+:jQ:kQ3V!#Czf!#B~L!#CzL!#DvL!#Cz~!#CzT!#C_~!#C_d!#nH%!#nQ-L!#nW,!#m|4MQ:H!#ml&!#nT'?!s/'D!sD&!#n0%!#n20!|^+!#CdD!#AL~!#ALSL!#AL<!#=l~!tM$!#=?53J!#=?1!#<a_Q!#<;~!#<;~!#<;~!#<;~!#<;~!#<;Dm!#<;0yeQ!s&'!#8f+TQ8U!#<;5K!#<;/:vQ!#;ya!&/~A!$bS$!#;ySdQ1JQ8D!#;yZE!#;y'zeQ!s&'5n!v9%!&%o2g01`kS:{!sl&!$Vp$8KQ8NQ8[O3S:|O3S:}eQ:}Q2bQ2?!$PW$:~Q:|O2Q2fQ:~g01b1Q3[g01c8S;0Q44Q2!&j|$c!s/,4F!s832!&k;$c!%y},;1Q3\Q4~Q69O1g01dNS;2Q4;O!s>/Q;2!&KJ'1S;3!sA3D!sT2!sG13Q2=!s4'!$XT-S;4g01e!'@]13!'&H&!s/+!s>+!s/+<O!''v-;5!s5/!s=,6Q6<Q6_g01f_Q2<Q3]O2Q8HO5S;7O7S;8Q!w2$;9dQ;9g01g?p,2fxQ3[Q!vq%;1Q;4!sk%Q8H!%~z$]Q3^Q3_Q3`Q;6Q52Q;6O1S;:p,1Mg01hJS;;g01i]!vO$1!u41!uI/3Q!u-;<O1S;=Q3\Q69Q3d!%5'%!s4+!$O7&!s9-g!s40h!s40i!s40j!s40k!s4+4B!s=-m!s=,7!s=-o!s=,M!s/'HQ66!$/U$;>!s:'!&ln%!s_,s!s40t!s40u!s40v!s40w!s40x!s4+66!s/'4!sF-{!sT0|!s40}!s40~!s4/40!s40!vw042!s403!s404!s405O1Q2=!{J%3!s$a!&,w$jfS;?g01klS;@!%dc%3iQ;>!%j]$;?Q!s=%1nQ3ig01m2Q1{Q66O2O4Q2=Q;?!$1'%;AQ3eQ65!t}&!%lA1!'6sR!s%~!s%06d!|'7!s$WS;B!s,%CO1S;D!sK;EO!%nn69Q11Q!s[$!%oI611Q!t'$!%oN71Q;C!sB765!w<6!tM$!t\-F!s^53fQ!s=8!#N8%!sB8g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=840!s=9!yl942!s=93!s=94!s=95!s=%!%x9-!s$c!t2$cQ6f!s/'i!s/'l!s/'o!s/&4U!s/'P!sA'v!s/'yQ2=Q6!#A[%S;G!t148!sM$cO2S;H!uH$c!sp&4U!#6z%HO1O3Q;G!sU&8KQ69O2S;IQ6;!s4%Q8S!&}k+Q3\Q!sB0Q!sB>PQ4D!s=6O!sY>NQ4;!th&I!#:>/9S;JQ5q!#Eb%2b!%~@$n:S;KQ2?!&G3$2S;LQ6;Q!s9,Q!s[$O4S;M!#Eh$;Lg01oC!#Ap+2d!#As%;7Q!&G{&8Q;MO3dQ2eQ2bQ5sQ;:O2f6f5f4f3f2Q4cQ:~Q:|!s+$!#GE+f0O3i3C1lpB013Cf1Q;8f0O6ONQ4{g020DQ5vQ5sO2S;NQ;NQ2hg0210S;OQ3ag0225Q;JO1S;Pf0!&D9$4|Q5vO1S;QQ2!%X>$239S;Rf0g024@g025HQ6<g026PO2Q;PO2O2Q4FO3S;SQ!&GA&f2f1O2!&GJ%f!vF$TO3S;U!#ST+3=!t\%7S!$yW,;JO4S;Vg028WS;W!s@$3RNGg029_S;Xp,2fxp,1RQ!#E+$Q;;O5S;YQ!sA&f!&FA+g02:`!uT$O2O1S;Zg02;bS;[!&F%$Mg02<i!sF%3S;\!sp$O4!#y3%;]i3D1R!vu$DS;^O2Q4{Q;NQ;^!s/'NQ2hQ!tq-Q!tT3!#F&$_g02=lS;`Q;`!u$$7Ng02>nS;aQ3iQ1p!&D>'!&EG${O2S;!$6<$3Q8<Q!sM&X!sM'!sB'S;c!u%&Q!wq'Q;Rf0!{F$Q!&L=,[O1S;dQ2:!}W%!sB/4RO1S;e!sB813Q4Q!#<^$f!sG%2=Q;QO1S;g!|/&!xe'hQ!xF0>O2i3E2R'!v\$ES;iO2S;jf0!vU$]!vU$O!x[$Pf!&KF%;QQ!yS/3!yS$;T!#Z0&!yE+Q;V!w9;1Q;ZQ!x50Q!tB%!t9'3!t986!t9V4!t95!t#57!t#V5!t#2!u8&!t#19!t#V8!t#3!sT@9!sT0!tS&!sT<<!sT2!sL9=Q;_Q!zq+S;k!%6S'!sW<!&QB';=O2O1Q!}p+Q;AO3!t>B>!t>0!vH%ef0O1Q;kg02?kS;lQ4|!s8$4|f1O1Q!&Rf$4|f2O1f1!#5f$fQ2<Q7[f3f2O2!s/%1!}4%!'Tm%!sI,!#5H$!s/$0!$$0$!ss$3O1!sA$!#xx&;nQ;m!sB&4O1!t$$!sB&g02@If2!tJ%f0!#`>'0012!s-%0i3F2b2!|g$Fi3G2b1!s2$G!vj$KS;oQ!uM4;n!y8$F!s+$GpB1!sO$pf0Q4qQ5uQ4qQ;6!~@$S;qQ;:!#r4%;6O!&{X&7[!sK$q!uU$!s1$:O2O3d!%_F$3BS;r!z]'!su,g02@mS;s!s7%O2dO3Q;!t3$tQ4c!#;%$!s+$!x-/!#8-+f0!#8,,u!xE+@!xE0i3H1b!uw$Hf1Q;qf0O6!sw;Q;q!sx-v!sx+?!sx0Q;oQ!v:2<!v:&wQ;_!v:'<!v:3w!v:,_!v:2x!v:1<Q2:Q!v5&<!v5&_O3S;y!v5'_!v54!t|,Bf0!{</!up'w!up5!sZ,AQ;w!s[,g02APQ;NQ;ifBQ2}!|O;B!v62QQ;!&^8+fD!#436>Q;rQ;tQ2u!u8$q!u>4!x6,D!}U2013HQ;xQ;y!sd'w!u|>E!u|62Q;_f0O!#fx$BQ;:!s3,f:O4O4i3I3Hms!s9$I!s?%!s2/i3J4__rc!s4$J!s{$Ii3K4Hinv!s4$K!#jd&11!#jd40!sh$L3Hfr!s3$L!sSEM2H!#?F$M!sRC!#<6$!#l3'!sL-12H!~s$N1e!u-$Ni3O5Hacc!u]%Oi3P4Hac!uK%Pi3Q4Hsok!s4$Qi3R3Hf!#jx$Ri3S3Hv!s3%Si3T5Hpin!sk%Ti3U4Hsc!#kD$Ui3V3Hs!sx%V!#AB<!}/-52g02AjO1!}6+!x7+0!sC%C?O1Q!#@^F;d!|L&!s2$!|L%!sF0e!sF-e!sF6f!sF-f!}4&!#@]0!#@Z3!wD%O2ei3W3R!$KJ$3Wi3X3R!$ON$3X!s9%!s2%i3Y3D4!#n3$Yi3Z3R!s3&Z!s+%i3[4AmH'!s4$[i3\4AmS!s4%\o").
Qed.

  (** +0x82c with head = hd: frame 504, the head cell's shadow, the head, a3 := frame 384 = S + 16, the store's
      shadow, head->time := hold, to +0x868 *)
  Lemma itm_t1 :
    exists R', mstepsF s6a_segs RNG (mkst R (zw itm_X) M s6a_rom)
                 (mkst R' (zw itm_C) (wbytes M (zw (hd + 8)) (Z_to_le_bytes 8 hold)) s6a_rom)
      /\ getr R' 13 = zw (S + 16) /\ (forall q, reg_in q [11; 12; 13]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H31 H26 HFA HS HSa Hh AmS Zs C504 C384 C48 Hhd Hhda AmH ZH WH FpF FpS FpSs FpH FpHs.
    pre.
    pose proof (ia_shadow_of_range (hd + 8) ltac:(lia)) as R8. rewrite shadow_of_div in R8. unfold SHB in R8.
    unfold itm_X, itm_C.
    symexF s6a_segs itmC_C 30%nat [true; false; true]
      [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 37%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (7, EVar 33%nat); (20, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^45); (35%nat, 2^47); (36%nat, 2^64); (37%nat, 2^48)]
      NoRegions [FA; S + 56; (S + 56) / 2 ^ 3; hd; hold; S + 16] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x82c))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-TMT1" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-TMT1" T end; fail]|].
    split; [rg HR (13%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.

  (** +0x208c with head = hd: frame 504, the head cell's shadow, the head, a4 := frame 384 = S + 16, the store's
      shadow, head->text := bit 8 of hold, to +0x20cc *)
  Lemma ifl_t1 :
    exists R', mstepsF s6a_segs RNG (mkst R (zw ifl_O) M s6a_rom)
                 (mkst R' (zw ifl_C) (wbytes M (zw hd) (Z_to_le_bytes 4 (hold mod 2 ^ 9 / 2 ^ 8))) s6a_rom)
      /\ getr R' 14 = zw (S + 16) /\ (forall q, reg_in q [11; 12; 14]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H31 H26 HFA HS HSa Hh AmS Zs C504 C384 C48 Hhd Hhda AmH ZH WH FpF FpS FpSs FpH FpHs.
    pre.
    pose proof (ia_shadow_of_range hd ltac:(lia)) as R0. rewrite shadow_of_div in R0. unfold SHB in R0.
    unfold ifl_O, ifl_C.
    symexF s6a_segs iflC_C 30%nat [true; false; true]
      [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 37%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (7, EVar 33%nat); (20, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^45); (35%nat, 2^47); (36%nat, 2^64); (37%nat, 2^48)]
      NoRegions [FA; S + 56; (S + 56) / 2 ^ 3; hd; hold; S + 16] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x208c))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-FLT1" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-FLT1" T end; fail]|].
    split; [rg HR (14%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.
End Rec.
End FXG.
