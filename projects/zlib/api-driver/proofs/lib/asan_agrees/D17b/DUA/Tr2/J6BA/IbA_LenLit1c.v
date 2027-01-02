(* ZIB_A, arm group LEN (g-residue,           ): a literal when the window is full, on the dsl ASan image (the ASan twins
   of J6BP/IbA_LenLit1p's ll_flush / ll_or_stop / ll_or_go), in the footprint form:
   - ll_flush: from the op dispatch ls_E (+0x1974) with op = 0 and left = 0: s9 = in_desc, ROOM's flush behind the
     shadow checks of &window / &wsize / &whave (frames 264 / 320 / 304): s6 = wsize, whave := wsize, out(out_desc
     (frame 160), window, wsize) through frame 296, s3 = window, ra = ll_OR (+0x1aa0);
   - ll_or_stop: out() refused: left (s6) back to frame 400, ret = Z_BUF_ERROR in s6 / s3, to inf_leave;
   - ll_or_go: out() took the window: a3 = s3 (put = window), to the store IbA_LenLit1b.ll_S.
   zlib 1.4 (unit-d           , paths by                       ls_E TFTFF to the call at + 0x1a64):
   - ll_flush: from ls_E (+ 0x1928) with op = 0 and left = s3 = 0: s6 / a3 / s10 reloaded (frames 264 / 296 / 400),
     the shadow checks of &window / &wsize / &whave (frames 304 / 320 / 280), a2 = window (frame 312), s10 = strm
     (`mv s10,s6`), s3 = wsize (frame 328), whave := wsize (frame 288), out(out_desc (frame 176), window, wsize) with
     s6 = window, ra = ll_OR = + 0x1a68;
   - ll_or_stop: out() refused (+ 0x28bc): `sd s3,392(s1)` (left = wsize), then + 0x273c: s8 = s3 = Z_BUF_ERROR,
     s6 = strm (`mv s6,s10`), to inf_leave;
   - ll_or_go: out() took the window: a3 = s6 (put = window), s6 = strm (`mv s6,s10`), s10 = in() (frame 400), to
     the store ll_S (s3 = left = wsize). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbA_DistPre IbA_LenSym2a IbA_LenLit1b.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_IbA_LenLit1c () := KReplay.lz_vm "#$=zC99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4LibA5ExecF9footprintI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!tAG1I!uQ=Z00!t_25Logic2eq00C8!wDT8PropExec4getrK!w=D1!w=>Z!vp/!tj-4True01C!t'@4BvWf!yUV2E1:SymEx2Expr2zw!to@1!v[83and00C56Stdlib6ZArith6BinInt1Z2lt!sB<3pow!sC<6modulo!t#>e!x;9or!t]>3addC;!|vUD17b3DUA3Tr27LayoutA8amem_rng!swdShadowA4shz0C<!ssa3D6A6Segs6a8s6a_segs!y1Y6MemRel4cellK!~#;3nat!zy4!sE21!v?k9s!s-$_of!{vA;bv_unsignedC!zs8notK!#4JB2!#77`3rng!zF=div!xXg8!v8%E19shz0_!wq@4list01I4!tb&9micromega:ZM!s1';!tw%!t]$!#6,3!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!tg8!sp2!}x=!v>%!uvG3!t\I3!wp<8B!sq&C!za@CZ!sT$Checker_soundK!#=n:1!xg=bool!#AA-!sF81!tZA=!tZ0C!{W<4find!|<@!x]F7!sIE3!#3[b4J6BA7IbLib6a?!#6n'_range!#7nj3SHB!#<tj!tr'apart_or!#D-=N00!#9-@5bv_eq!#9$76eq_!#3M4!y~'x00I!#8{_7mstepsF!#E^amkst!#?#m7s6a_rom!tbV7CatExec6wbytes!#I]:?!s<26BvBase=Z_to_le_!sc%!#@MW9!#FX$Tac6reg_in!#;_A2!~hB!sF-5Lists7ListDef6Forall02I!#BEX!tv%8sidecond00C!snac_denot!vTc3mkEC!#C^;app!w]dNoVal!xLd2F0!uadF0'K!x'i1K!#R/?5Instr;branch_!sX&!#Nwb4e!#>K$!u8i5!t^j2!v$T2!u8j3!sn`6region01!#SWded!#N8_<cell_read_at!#:478!#:4$_r!#BYH1!#KV<mul!#T9<of_na!#Tv<9mod_small!#A75;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!vb9!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#F:;3nat!#>i`3rdn!#R`C1!#=MRbytes_le_to_Z!yF<7add_0_r!sG<>pow_pos_nonneg!#BS7!#^W$!#[0<:pow!sf&!w269SatDivModCZ_div!sP&!sWJmod!sW1!#IP?3!#MRE6!#?CB1!#>S_9scs!#>Th=!t^%_o!}{$!#N573and!t~[!t7,7pins_ok!#N~<prod!#HFW!#:L6!#On=!t6$!#PV<:comparison!sl>!sL/2!#9Pdvv!v~c8vb_go!#B^e8f!soj7rg!so$I!#=Tf!#Gk`7flat_ok!#F~<snd!t0`6sok!t/@fst!#6|J>Riscv!sE+8store_ok!#=g<to!#=g?3sub!x<c>symex_!tZ'!#7j2Peano2l!#7h54Znat5Nat2Z6inj_le!#;rA7!#?<%!{/d!z>&!{/W!#Ty,6acc_in!ska<rng_acc_lit!#<7=div_mod!sG<=mod_pos_boun!sMBneg!sM25!#@I$PreOmega1Z;div_0_r_ext!sL>mod!sL4!u14!#5f$e!#;b5!#h\:!#b>D5Psatz06!sOK4!#_7=3Pol!#wXA!t_L2!u\N2!s{K5!sOK7!tLN!#ffF!#beE5!#C975False0!#u9g9!#b%$Sym=!#c'+di!#;]Y7!~c%F7accs_ok!sla8run_accsC=!u_a4J6BA<IbA_LenLit1c3FXG5llU_C!#5Db4RVal!skc;entry_state!#:i;6length!vra<symexF!#l\%!#<h^9sym!u$%01!#?Q`s!ut$00K!slg!tZa!uK-!#A0`3run!#Aq`reg!|Q]!v3+_r!$$F[!#E$,chang!#Y|Z!sn-sr_pins!uJ`5sr_i!#Dcainv!vyc4s_pc!sh`9mem!#P[^!v-+_log!#w_9x01!#^/;tra!wQb6sr_get!#v&g;IbA_DistPre4ls_E!#8C{_OR".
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

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac rz := f_equal; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia.
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?szwrap64_small, ?szwrap32_small in Hms by lia;
  lazymatch type of Hms with ?T => first [exact Hms | idtac "HMS" T; fail] end.

Definition ll_OR : Z := (addr! (AddrA.f_inflateBack + 0x1a68)).   (* out()'s return in LEN; 1.3.1: + 0x1aa0 *)
Definition llU_C : cfg := CFG [] [] [] [AddrA.f_ib_out] [].
Definition llL_C : cfg := CFG [] [] [] [pcb_leave] [].

Lemma ll_OR_ret : ret_ok (zw ll_OR).
Proof. unfold ll_OR, ret_ok, v_jalr, jalr_tgtZ. apply bv_eq. vm_compute. reflexivity. Qed.

(** op = 0, left = 0: the window to out() *)
Lemma ll_flush : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S ZP PUT W ws OD : Z),
  getr R 9 = zw FA -> getr R 10 = zw 0 -> getr R 19 = zw 0 ->
  0 < FA < 2 ^ 59 -> 0 < S < 2 ^ 47 -> S mod 16 = 0 -> 0 < ZP < 2 ^ 47 -> 0 <= PUT < 2 ^ 63 -> 0 <= W < 2 ^ 63 ->
  0 < ws < 2 ^ 31 -> 0 <= OD < 2 ^ 63 ->
  (S + 7176 <= FA \/ FA + 472 <= S) -> LayoutA.amem_rng S 7176 -> LayoutA.amem_rng FA 472 -> shz0 s6a_segs M S 7176 ->
  cell s6a_segs M (FA + 264) 8 ZP -> cell s6a_segs M (FA + 296) 8 PUT -> cell s6a_segs M (FA + 400) 8 AddrA.f_ib_in ->
  cell s6a_segs M (FA + 304) 8 (shadow_of (S + 88)) -> cell s6a_segs M (FA + 320) 8 (shadow_of (S + 72)) ->
  cell s6a_segs M (FA + 280) 8 (shadow_of (S + 76)) -> cell s6a_segs M (FA + 312) 8 (S + 88) ->
  cell s6a_segs M (FA + 328) 8 (S + 72) -> cell s6a_segs M (FA + 288) 8 (S + 76) ->
  cell s6a_segs M (FA + 176) 8 OD -> cell s6a_segs M (FA + 184) 8 AddrA.f_ib_out ->
  cell s6a_segs M (S + 88) 8 W -> cell s6a_segs M (S + 72) 4 ws ->
  (forall x : word, S + 76 <= bv_unsigned x < S + 80 -> M x <> None) ->
  rng RNG FA 472 -> rng RNG S 7176 -> rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw ls_E) M s6a_rom)
                (mkst R' (zw AddrA.f_ib_out) (wbytes M (zw (S + 76)) (Z_to_le_bytes 4 ws)) s6a_rom)
    /\ getr R' 10 = zw OD /\ getr R' 11 = zw W /\ getr R' 12 = zw ws /\ getr R' 1 = zw ll_OR
    /\ getr R' 19 = zw ws /\ getr R' 22 = zw W /\ getr R' 26 = zw ZP
    /\ (forall q, reg_in q [1; 10; 11; 12; 13; 19; 22; 26]%bv = false -> getr R' q = getr R q).
Proof.
  ltac2:(KReplay.run1z (kr_t_IbA_LenLit1c ()) [] "#/,dp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000g0018S1!s-$[S11g0029S12Q!s%1g002^S13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g003CS1;Q10Q11Q!sP%<O1S1=O1S1>pB1!tH%3eQ!t@$4QS1?!t7$!t/&@O1S1AQ1:O2S1Bg0056S1CQ!s%4g005TS1DQ!tC$5nS1Ef7g006oS1FQ1Ag007RS1GQ1?Q!u+%HO1S1Ig0080S1Jg008LS1KQ1AQ1IO2dO3O2g008oS1Lf6O1O3Q!t+$Q1Ef8Q!sz$Q1G!ty$!tr$MO1S1NQ1JQ!sk&N!sk$S1OO2Q1Lg00:3S1P!so19!so-?Q!ta%QO1S1R!so-R!so&S!so$Q!sj%g00:QS1Tg00:lS1UQ1Pf9O2S1VQ1Uf9g00;HS1W!tq'!vl&X!t8'!w&%!s/%!sB&YO1S1Z!s2%[O1S1\O2S1]O2O2Q1TQ!t#&Q1WQ!sm0?!uv&^O1S1_O1S1`O1S1aO2S1b!sc%D!wf%;eS1cf:!sb$!yD$dO2Q1PO3!t,$!u8$!xT$eQ1Uf:Q!sd'Tg00<ES1f!sG&!sD&!tU5!u7$gO1S1hO1S1iO1S1jO2S1kO2O2S1lQ1l!t9$e!si3!sV$mO2S1n!tB%lg00<aS1oQ1fg00=;S1pf@!vk'2!v['!|&2!v[$!s$'S1q!s1,rO2fAO2Q1fQ1pfA!so1[!sN,sO2f@O2!z8$=XS1tfAQ1rO2Q1tfCQ1s!s?$>ig00@6S1ufFfCQ1rO4g00AJS1vQ1ufGQ1pfE!tz46!ti/w!so$BLS1xQ!s%7g00BkS1y!sT%zO1S1{O1S1|O1S1}O1S1~O1S20O1S21fCO5Q!tJ%HQ1pfF!vF7HO1S22!tR-23O2Q!sc0IQ1pfG!sc1!w-/!zi+24O1S25O1S2!uL/27!sx$!sg-?!{R1!s82!s%'!te%S28O1S29O1S2:!s|,!s$1S2;!t}+JQ1pfH!t}4Q!sN%<!sW'=!tc$g00CJS2>!uY6^O1S2?!sS%@O1S2AO2O1!t5+KQ1pfI!t542Q1MO1S2B!s_%C!t='D!uz%!t8%!tl$!uN%E!s{0LQ1pfJ!wn4?Q15!ue1F!su/!tT$2<O1S2G!su0MQ1pfK!su4Q!sp/H!wc&pfJQ!uY$!sc'NQ1pfL!sc3!uO%!sc'I!sc+KQ!uA$!sc'OQ1pfM!tf$:O1S2J!sO+LQ!ts$!sO'PQ1pfN!t4&2@!s}%K!zA%H!sL+QQ1pfO!tZ1_!tU,L!yw32!ug1!s5129!u9,!s$3S2M!tC+R!tC%2A!t\%L!s?+SQ1pfP!ug$Q1|!s?%:Q1T!#3M%R!uX$g00D\S2NQ19f0O2S2OO2Q1UQ2!v9$R!v9$CO1S2PO2!#3`%EFS2QQ1DQ1>fVf1O1g00E_S2RQ1=O1O3O1!#=-$i201xpB1120g00FAS2SfVfSQ1sO3Q2SfWfSQ1r!s2%XQ1pg00GCS2TfT!#7E0!}l&UO2S2VO2!v^:!s%>?!s%@i!w,=!s$=S2W!tX&qO1S2XO3g00G`S2YQ1ufXfUQ1rQ1pfU!w^$S2Zp-0!#:e$I7S2[g00IWS2\!vZ$JCS2]Q!s3'cS2^Q1Cf1O2S2_g00KAS2`Q1C!sE$K_S2ag00LCS2b!s;'LnS2cg00MMS2dQ2dg00MmS2eg00NMS2fQ!sQ&Q2cQ!sG$Q!sB$O1S2g!sB;US2h!u#%P@S2iQ1CQ1PO2S2jg00PcS2kg00QJS2l!sA$3O2S2mO4g00QmS2nO7S2og00RM!t/7f3O6S2pO7S2qQ2RQ2dO1Q!tZ9Q!tU$Q!tE$S1S2rQ2mO4Q!t0%sO8g00SX!s_,eO2S2tg00T:f0f2g00TlS2ug00UFS2vg00UfS2wO2S2xQ1DQ!s9$VFf0f2O2Q2wO3dg00W2!uf%f1O3O4S2yi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__p!s4%5S2z!xz%!#@E+!}-${!x`%|!}T$P!s3%}!|W%!|R$4!s+$5S2~f0Q1UfVQ1bO2fVfLO3i267__arith!tO$6Q2[!yg$Q!yo,WQS30!vD&!ye%!w8CQ2kQ!xh&rO2S31!w>&Q2tQ2y!v%%!uu%!ul%!uD%!sS$f0!tV%S32!uc&!t_2Q2_!tU,a!tU9!zv8Q2p!u-BmQ!zZ$WoS33!s7$!u9%XO2S34Q11Q1`O!xF$!y[%35O7S36!zEHg00XRS37!t6&31O3S38Q2rQ!t9%!t-&!#3|$gO1O1S39O!sL$:!t>&O8!v];!yC%!y;&3;!y;+f1Q1Uf0!x]$S3<O2S3=!#7i%1!w`&>!#6/+39O1S3?O2S3@O2!yV63A!yV$Q1PfV!yV'!ws%fA!woC!wX:!wUCrQ!vQ+!wS%2AO2S3BO3S3C!wN+D!soA3CQ2kQ38!vf'7!vfAS3E!|r'ff0Q1pf0!tE&FO2S3GQ1UQ3F!s>%!vc%HO2!vO$!sc$If0fVO!s~%6O:!#<@%XQ2>Q2ZO1Q1xQ1yO1Q1PO5Q!#8C$YfV!#8C%VQ2EO2S3JQ2zQ!}f'W!}f%WfM!w6'Q32Q3;Q!wW-W!sG1fB!wW~!wW1!t~$KO3S3L!wW+M!wWBL!wWRN!wW5!tE$OO2S3P!wW$OQ!wM1Qf0fW!wM4YQ2>Q3J!wM9ZfW!wM&WQ2GO2S3R!wM/X!wM%XfN!wM=X!sG1fC!wM~!wM1!t~$SO3S3T!wM+U!wMBT!wMRV!wM5!tE$WO2S3X!wM$W!wM2Yf0fX!wM4Z!wM$R!wM2g00Y5S3ZQ1pfX!}%&[Q!#8PooQ!#7[$\!#7[+!wHWj!wH$!#4/+]!#4/G!#871hO1S3^!#82$_!wJ+!#84B!wI&2{Q!#7w$`!#He&P!#7}$!vU%aO2S3b!wX$a!#80,^O1O2S3c!wh&!#8/'f0fYfOO!t7%6!#Ym%fg00ZRS3d!ws$[O1S3e!#IX$3eQ3@O2O2Q!ws%Y!}E&f!wsY!wTi!#4++g!#4+G!w9Q!w-5!uh$hO2S3i!v2$hQ!vv8ZfP!vv3Q!vq&fO1S3j!vq&j!vq1Z!|i&k!vq~!vqD!#3P+l!#3PG!vqc!uh$mO2S3n!v2$m!vq9[fQ!vq;kO1S3o!vq&o!vq&g00[^S3pf[Q1r!s'$Q1pf[!|9&qfIfIQ3EQ3If0f\!#4Z'8Q1o!#Ac$!t$$qO1S3rQ1G!#Pd$2f[!#_<'[!#^h$3r!x-%pf\Q1r!s'$Q1pf\!yA&sfJfJQ3NQ3Qf0f]!t6;sO1S3t!t6-\!t6+\!t6&t!t6']Q1r!s'$Q1pf]!v^&ufKfKQ3VQ3Yf0f^!t6;uO1S3v!t6-]!t6+]!t6&v!t6'^Q1rf_Q1sQ1pf^!t6&wfL!t6-_!t6;wO1S3x!t6-_!t6+_Q1sO2Q3x!wk&]6S3yQ10f0O1Q10f1O1!xL$DQ10f2O1f1f0!#i:%CQ2Nf3!#N8$Nf3f1O2O3S3z!y@%!sI,2f1!sI%2f0O2!sc&0f3O1!sA$3!sV%S3{Q3z!sB&4O1!t$$3!#m9']Tf2!tJ%f0n20010!s#$12!s-%0i272b2!{?$7i282b!#Nn$8i291n!s1$9S3|Q!uR43{!{9$7!s+$8!s+$9S3}f0Q1!#ke$9!#WW,!#b,:!s;5M!#Vh'3~!#W,=40Q1JO3S41Q1LQ40O1S42Q2uQ1CQ40O2!vc+Q19Q4!ve%!s1$2O2O3dO4i2:1H!xc$:S4!#mq'!u,$!t&$Q1K!s2%O2dO3Q42O3S44g00^8S45Q1:Q41!#pC$^TS46Q1B!s%$Tg00^nS47Q1uffg00`6S48p,2fxfdf1feg00a7S49O5Q!s>'0Q1LQ2MO1S4:g00bJS4;feQ1LQ1pfb!zo%4<O1g00cLS4=Q1|f^!x~$49O5O4!y}':Q1Ef0!#p%&N!v?&>O2S4?Q1Lf]!#pS$!sS7G!#d~$4@!s[&AO2S4BQ1Lf_!s[?25O1S4C!s[&DO2S4EQ1Lf^!t8@3O1!sX&FO!#qQ$!y>8!s2+!sA'!y#AGO1S4HO3S4I!tH9R!tC&JO2S4K!tuD2?O1S4L!s[&MO2S4N!v/D!tw%24O1S4O!tf%P!sh&QO2S4RQ1Lfa!sh%0Q1AO1S4S!#Z-'dIS4Tf0g00ePS4UQ4SQ4FQ!s/&>!s/'A!s/'D!s/&!tL+4OO1S4V!t?$!sK'J!s/'M!s/'QQ2[Q4SO1S4WO3!s$22g00f0S4XO3S4Y!uZ,2f1O2S4ZQ1Eff!#4_$!#cs&;1q!~\$;!#dW$!s$,i2<2R'pB012<O2i2=1b!s3$=Q3|Q!#3002M!vD&[Q4:!}}&2!w:$\!~$1[!~$,:!~$&!}{']!}{0!sx$!}{&2M!}{&:O3S4^Q!}v&[!s+$!}q,Q!}l%g!}O+eQ41ffQ!}c1f1Q4;ff!}U&c!}U&_O1Q!}P%_!}P8!}8%!z/2!|p%`!s;2E!y|0!{4/!zt%!z?2!zT%!sk3!z#$b!s;$4SQ!x8+!x/%g!x//!x&9!w|'!ww%g00fPS4`g00g1S4ag00h9S4bQ1ufdg00i?S4cfcg00jCS4dQ1CQ4UQ1Cfb!s-&`!s-&_!s-%!#p#%a!#@S$4eO1S4f!sA3EO2S4gO1S4h!sA&4e!sm&^!sR3!wJ$iO1S4j!sR'g!sR&]!s7'i!s7&\!sc';Q2[Q1CO1O3S4k!{q4!s$&g00j`S4l!s0$kgS4mg00ljS4nO4S4oO3S4pg00mnS4qQ2wg00o6g00ohS4rQ1PO1Q!s-&O4S4s!};$ag0110S4tg0128S4uQ!#yF9!s%T21O1S4vO1S4wO1S4xO1S4yO1S4zO1S4{O1S4|O1S4}O1S4~O1S50O1S51O1S52O1S53O1S54O1S55O1S56O1S57O1S58O1S59O1S5:O1S5;O1S5<O1S5=O1S5>O1S5?Q1wQ21Q!uG%!s:%@O1S5AO4S5B!ur%Q4tQ5?Q23!sP-!sK$CO1S5DO4S5E!sP17!sP,!s%>!sf%FO1S5GO1S5HO1S5IO1S5JO1S5KO1S5LO1S5MO1S5NO1S5OO1S5PO4S5Q!t@'qQ4Xg013@Q!x+55R!tf1=!tf&!tC%SO4S5T!sH-SQ1P!tj$y!sl1U!sJ's!su1D!su'!u5$VO4S5W!sH-V!su:X!sl1H!sl'!uv$YO4S5Z!sH-YQ1P!sH'!v;$[O4S5\!sH&!uX3F!sQ'!va$]O4S5^!sH-]!ta:_!sl1I!sl'!wJ$`O4S5a!sH-`!sl$|!sH$!wg$bO4S5c!ta:J!ss'!x5$dO4S5!~t$!|c$42g015:S5f!sR$!#|I3!$%-/5gO3S5hQ5fQ5d!tR$G!$4Q$5iO3S5jO2S5k!tK1K!tK'!yU$lO4S5m!sH1L!sH$r!#CU$5nO4S5oQ2[Q4aO1O3S5pO3S5qO3S5rO3S5sO3S5tO3S5uO3S5vO3S5wO3S5xO3S5yO3S5zO3S5{O3S5|O3S5}O3S5~O3S60O3S61O3S62O3S63O3S64O3S65!#</%1PO2S66!#</$g016@S67Q4o!wq+2S68Q68O3eS69Q!#7u%!sG$sO4eS6:Q4`!uR$pQ5BQ64g017DS6;!sN%1pfbQ1w!#|l$`f`fLg018NS6<!#8@$1C!tH%faf0O3i2>1zpB012>Q!#UkA!#au@g018lS6=!#uf+!#a/A6>!tY,0f0O3!#`l%6?f0fa!#O`&Q1cf`!#\[$g019SS6!$3~$5O1S6Ag01:0S6B!#6_$6CO2S6DO2S6EO2g01:PS6Ff`Q6Eg01;3S6GQ!#Us&f`O2S6HQ1U!sF$O2S6I!#UN$!s;'!#]w$6@Q6AQ6AO2S6JO2S6KO2S6L!t,$;^S6MQ6HQ6I!s+$Lg01<GS6N!s4$HQ2up-0Q6HO2O3g01<mS6OQ!$=8%U!um$!v%$!#fe$!$=L$1=RS6PQ1Uf1f0O2O1i2?1y!sM$?!sS%S6Qf`f`!yb%f`O2Q6EQ6Kg01>0S6R!t-'!s%/W!t:0!s19W!sS&!s}$g01>VS6S!td+?9S6TQ1W!td&4O2i2@1m!sc$@!#QC%6UQ1XQ1X!{L'XO2S6VQ6DQ6JQ!tg86@!tgE!sJ$!tg+Q!tb'Q6TQ6@!t],!tX1W!wz%!sZ'!x'$XQ6CQ!yH$?]S6Yg01@BS6Z!t\-BQ6B!tT;Z!sr'Bf0O1!t>&0S6[Q21!t;$XO<OBOBS6\O<O6Q!#_Fzs!#ycE!#g:,9O3S6]!#_#'S6^!#_&L2}!zE$!$-z,8!#4J$_O2O2S6`!#_#1afV!#_#'4O3O6O8Q46Q2]Q1=O1S6aQ6a!#G0&;Q6aO1S6bg01@aS6cQ1u!#Sa&Q67Q4cfdQ!#F/-c!s-&aQ!#F7/!#E@%b!#F/$6dO1S6e!sA3!~;$fO1S6!#ER%Q6d!sm&!#Fv,4<O1S6!#FQ&6!#Fu%!#FQ'4<Q!#F6'!#Ej;Q4lO3Q4mQ4nO4S6iQ5?O2S6jQ1wO2O1Q21O4g01AaQ6af0O2S6k!#\i&g01BCS6lf0O1Q67Q6iQ5AO2O3O2i2A2bs!we$AO2e!#8_-5BO4e!#8\,EQ63Q!#8W/!$?>&_f_fKQ!#8R$_!{X$D!vf$!#6w$012>Q6>Q6?f0f`!#6z-_Q6EO2Q6F!s0$Q!#6@-_O2S6mQ1U!sK&S6n!#6@%!s;'KO2S6oO2Q6MQ6mQ6n!s+$oQ6N!s/$m!#5x&mO2O3Q!#5s<6Qf_f_!#5I%_!#5I&Q!|z_!|oj1!$6n$!$'D'6pO7!}{+!||ES6q!ug$!vq'!y&$r!$&>%kO2S6sO2Q!|y1S6tf0f`fU!||7!|t/6bQ!|g2j!x}$!zG&Q!z;,Q!z61D!z6%!z09E!z01QQ62!z02!$EN%2;Q2;fJ!z2%Q2;!z3+Q2;!z4-!x%3!$23P!#zE$;O2S6uQ6=Q6u!#?cA!tQ+Q2;O3!$26&Q1cQ2;!{Q'!s1%!{R/!t1&vQ1U!sN'S6w!{T&!s<+!{U$x!{U&vQ6w!s+$x!{U$vQ6v!{U'v!{UD!tn%!#Yg&;!{X3!vRD!#qT[!v^+S6y!sVA6uQ2kQ!#9S,!w8=!vB/_O2!$6M+!zxP7!zxFP!zx?Q!zx1RQ61Q!#H-05RO4eS6z!sL-TQ60!{F2!$L1$Q4fQ4ffI!{F&4f!{F,6e!#6T4Q6e!#6U,Q4f!z'+!s1$!z'04fO2S6{Q1U!sN'S6|!z'&!s<+!z'$}!z'&{Q6|!s+$}!z'${Q6{!z''{!z'E!u@$!#kk&f!#6]~!~'GWO2S6~Q!$AP/70!#7=G!$:3&S71!#7,P7!$AW$!wG$2Wf0O2S73!#7,$3@O2S74!#7,475!xD$f9!#7-W=!{4FSO2S76!{7=T!{71UQ5~!zL0!tV;fQ1L!#u^$!#Uz$!tR81P!tG/!{3%S77!{r+4f!#Va'1PQ1Pf;!tJ&1P!{p,1P!#88kjQ6=Q2j!#8,H!t`$!#8,01P!#O80B!ut+1S78O2S79O2S7:!}K%1PQ7:!}K01PO2S7;!|O$PQ7:O2S7<!}K%!s<+!t//!#z:'S7=O2S7>O2S7?!}f%7;Q7<!s+$?Q6N!s/$;!}f&7;!}fE!t\$Q66Q7:Q7>Q!#O[^!#Ns'6VQ79Q7=!#Nh_!#N7'6XQ78!#s['6YQ!#N#K[!yl,!sd&!#P]%!vm,@!#N%$!#;P~2r!z%/!sSC!#D?-<!#D:'!#;X@!yJ3A!#lN$!#;`0S7AO8Q1p!|{$PO2g01C@S7BQ4fO1O6!#3oC76!s]$!~HB!#3t$!#\k'O3S7C!#3y:U!#3y/4sQ5}Q!#\~/WQ5|!#;v1!$_j%4hQ4hfH!#4P&!v\$!tV&g!#;v6g!#;v/h!#;v+h!#;v3hO2S7DQ1U!sN'S7E!}Q&!s<+KO2S7F!}6&DQ7E!s+$F!}6$DQ7D!}6'D!#;vEhQ4h!#;v&h!#;v272Q!#8i$gf8!#8iWD!#8iEVO2S7G!#8i<W!#8i0XQ5{!w?,!#7l-h!#7l1:Q!z2+h!yS$Q7BQ4h!z,IG!z,:!yf=X!tv1ZQ5z!yT2!$dW%4eQ4efF!u;'e!yT-d!yT-1!#cI\3CQ6=!$Av+!$A#E!tM$3FQ3F!#cC&f0fb!zu0e!zu,e!zu4eO2S7H!z_$!sN%S7!#bb%!s<,!zu$J!zu&HQ7I!s+$J!zu$HQ7!#bC&7H!zuFeQ4e!zu'e!#Cmg!#]HD!$E\H!#Je,!#]7L!$Dy'!#Js$!#\}1bfXO2S7K!}7VH!}7FYO2S7L!}7=Z!{?1\Q5y!zz0!#BzC!tM9f`!#Bt4!~',eQ21f^f^fA!#[0%^!zf+f_!#[05_!#[0-^!#[0'^!#[02^O2S7MQ1U!sK&S7N!zf&!s;'!ze$O!ze&MQ7N!s+$O!ze$!s8$!ze&M!#[0D^f^!#[0%^!zb36qQ6tf0f_fT!#6X31p!vx$!#4`&e!#4`HL!#4`&!x\A[!#Pf>\!#Pf25xQ!#PR/^Q5w!#5+1!$sO%4jQ4jfG!y0'j!wu+Q6h!#;Z6h!#3c/j!#3c+j!#3c3jO2S7PQ1U!sN'S7Q!w{&!s<+!w|$R!w|&PQ7Q!s+$R!w|$PQ7P!w|'P!#3cEjQ4j!#3c&j!#;Z;hf7!#;ZWF!wkF]O2S7S!wn=^!wn1_Q5v!w?,!#;Z-j!#;Z19!#;Z+j!yx,j!yxIS!#;ZS_!tv1aQ5u!yT2!$xN%4gQ4gfE!u;'g!yT-f!#;ZiLQ6=!$Q|+!#;ZKOQ3O!#;Z;g!zu,g!zu4gO2S7T!z_$!sN%S7U!zu&!s<+!zu$V!zu&TQ7U!s+$V!zu$!sN$!zu&T!zuFgQ4g!zu'g!#;Z~!#;Z-!$UbG!#;ZX!$UM&!#;Z4Q!#;RWI!}/F`O2S7W!}/=a!{71cQ5t!zr0!#WND|!#;R7_!#;R>gQ1|f]f]f@!#;R%]!z^+f^!#;R5^!#;R-]!#V&3|O1S7XO2S7YO2S7Z!#;p$]Q7Z!#;p/]O2S7[Q1U!sA$O2S7\!z|&!s;&!s~/5iO2S7!sY$^O2S7_!{9&[Q7\!s+$_!{9$[Q7[!{9'[!#<-D]f]!#<-%]O2Q7ZQ7^!#UylYQ7]!#UylXQ5i!#UtR|Q5i!}g&!v^%`O<S7a!#Uh'!#c5oo!#rlSh!#rl-7b!#be,!#sxl7!t2-!$erN!#s]$nO2S7c!zT%!#}z47O1!$DX&!#Gu/^fS!#BQ7g!#;W+g!#;WHW!#;W'|!#3[>b!#BQ>c!#BQ3s!#BQ0eQ5r!#;{1!%4z%4iQ4ifD!#4/&!$|;$!tN$4<!#;{iTQ6=!$c-+!#;{KWQ3W!#;{;i!#;{+i!#;{3!{n$dQ1U!sN'S7e!#3}%!s<+KO2S7f!#3h%dQ7e!s+$fQ6N!s/$d!#3h&d!#;{EiQ4!}:'4i!#;{~!#;{-!$flG!#;{X!$fW&!#;{jJ!#;{Ed!{F?e!{F1kQ5q!zo1!$cS%fcQ5gO2f0!$cE&Q4<Q5iO2!$Qz%K!$O\,>g01CaS7gQ1XQ3?O2S7hQ!#bb%XO2S7i!ye&3?O2!s?&!%&R/000S7j!#j,&!sY$kg01DIS7lg01DeS7m!t&%!$cK$!$bd$B2Ha!tN$BS7nQ7kQ7l!t6'!%'W0BS7oQ!tl%2UO2S7pQ!ta+2U!ta+2VO2S7q!td1r!t#&!tO%2U!tO,!tI's!tI0!sk%t!tL1u!tL&1jO2S7v!tL,1j!tL+1k!v/3w!tI01j!tI5x!tI0!sh0!sF$yg01EIfg!td$!#?-%gO2Q7t!t|'Tfi!sC$!tJ1!t}'aO2S7z!t}-a!t},b!t}3{!t}1a!t}5|!t}1b!t}3}!tF'\O2S7~!tF-\!tF,]!tF280!tF1\!tF481!tF1]!tF282g01F:flQ!%RG$!vE$l!s0'!s;-Q1cfn!s6$!vM9mO2S83!u,-m!u,,n!u,34!u,1m!u,55!u,1n!u,36!#6G%!#5j1g01FkS8!%%f$^Q1Cf2O2f!#o#'O4S88!#63Ag01GIS89!#5k8!#6&?!tE%!%@9$!%Wu%2S8:Q31O3!#|h/!snH!%'u&1sO2S8;O3S8<Q2rQ8:!#oq,!#8+%!t}^!t5'5gO2O3S8=!%,H+8:Q3SO3S8>!u-N8>!sw'iO2S8?!uq%!%-A2K!t;%@!#9NKi2C4__x!#6s$!#GG'oQ1fQ3>!#7P+f0!vN&Af1O2O2!#7z+1!uX$S8BQ1pf2!$^C$8C!#80'8C!#80'1!tm$S8D!#:U2!s+$Cf0fpfqf_O!%1o%i2D8__sat40!u-%Di2E!s8'!u:%Ei2F!s8'!s\%Fi2G!s8'!$ej$Gi2H!s8'5!s8$Hi2I!s8'6!s8$Ii2J!s8'7!s8$Ji2K!s8'8!s8$Ki2L!s8'9!s8$Li2M!s8&1!#u_$Mi2N!s8'!u&%Ni2O!s8'!u&%Oi2P!s8'!u&%Pi2Q!s8'!u&%QQ1pQ4i!#F'+iO1O6!$xc+!$SG$5?O2S8E!wF$!s<-dO2S8F!#F5$!wL+F!wL'Q8E!#<W'!#=\0k!#=\0mQ5p!#Ej1!%S8%\f\fC!#Q]%\Q!#D@&f]!#Q]5]!#Q]-\!#f1'\!#f12\O2S8GQ1U!sK&S8HO2Q1TQ!s;+!yP$I!#D?$8GQ8H!s+$IQ6N!s/$G!#D?%8G!#Q%D\f\!#Q%%\!#f1:]fRO!#a/VK!#B%El!#B%>m!wK1!$ZT'!wP2!%W2%2MQ2MfB!#BK%2M!wS+Q2M!$?[qMO2S8JQ6=Q8J!$-TH!tk$!$?[1M!#J6'!s1$!$?[0!t1$KQ1U!sN'S8L!xt&!s<+!xu$M!xu&KQ8L!s+$M!xu$KQ8K!xu'K!#J6D!tn$Q4\!xp1!$'%|!vV-!sS?8J!$?PM!v7,!$?P\L!zrFn!zr?oO4eg01GmS8N!zw%O2O6!s$Mg01HNS8O!sx+!$hh'65O3O4S8PeQ8Pg01I!s?%!tJ$eQ6i!$yW%aQ5!s['!$d8'!$dc'!$eo&!$fB+!$fT+!$g#&!$gR'!$h#'!sS,!$hd'!$i7&!$ib'!$j7+!$jb&!$jt'!$kI'!sn,!$lK&!$mn'!$nI+s!~D'!$Sp:!s$7S8Qf0O4Q!vV%eQ6iQ8QO4S8ReQ8Rg01JcS8S!x<$:Q1Efe!$}8&IQ1JO3O2S8TQ1Lfd!%#03eQ4>O2S8U!y;$PO1O3S8V!sI3JO2S8W!sI/XQ7lO2S8YO2f]Q8SQ8VQ8Yf\!s1$XQ7lf[Q1JO4O4!$z2-!tT$Q!$XT$e!$XT/!$W]&!$we&!$X\%!$X9%c!$XT$8ZO1!s>3EO2S8[!s>+8ZQ!$Y=3!${q$!sE%[Q!$Xm04!s/&f^!$XKK8\Q5?O2!vi1!v_%67Q8\!$3v,1S8]!sL0WQ!s7$7l!#='$S8^eQ8^eg01K>Q8\feQ4Ug01LFS8_!$Y1$LfS8`O2S8ag01MnS8b!u>$`Q1IQ5?O4Q4UQ8aQ!s=,N!$o~+!sB4R!sB-2[Q8!zE+S8cO3S8deQ8dQ8S!#=C+eO2S8eQ1UfeQ1]O2S8f!#7M$!sH+cO2S8gQ1Ufc!$E$$8hO2S8i!sK0bO2S8jQ1Ufb!$UT$8!s'$l!sK/!xB&d!xZ&mO1S8nO2S8oQ1UQ8n!t+&pO2S8q!s_9!x{$rO1S8sO2S8t!s_$s!s_&uO2S8v!s_08mO2S8w!sM$m!sM&xO2S8y!u40aO2S8zQ1Ufa!u4&{O2S8|!tS9GO2S8}O1S8~O2S90!t+$~!t+%91O2S9!v_0Q8rO2S93!sM$r!sM&4O2S95!sM&!$k}'nO2S96O2S97!sh1}O2S98!sh$}!sh&9O2S9:!sh'!$]M%!u3$9;O2S9<!sA'!$Qv&!s]%=O2S9>!~;%9?O2S9!s=$AO2S9BO2S9CO2S9DO2S9EO2S9FO2S9GO2S9HO2S9IO2!~`$eQ8f!%Tz-f!yS$fff\!#Ih&!%bK~!%bK;!#h{0[!#j/-9JO7S9K!#Ot'9J!%a6H!%a34]!~8$9L!#i6%]!#Ln55!v4$Q1Pff!v41O4!v]$iQ9I!s/$gQ8h!vf/d!%Xb$dfY!vfd!%dw,71!ubP3=!uQ%!yH%M!uT>d!tz1!uT&lQ9H!s/$jQ8k!xvtsQ2!$c0-2s!%fFI9N!x9+Q6r!%FF$!%lD69O!wQ%c!|\$fcfX!{9~!$eK0p!uAKP!zT/6sO2!zJ&k!zJ7S9Qf0Q8g!uA/!wp&qQ9G!s/$oQ8p!uUs70!wp[R!wp,73!wp>S!zG%!#7@$e!#9N$9TO1S9U!z{$Q9Uf<!x+~71O7S9V!|vTS9W!x//74O2S9XQ!|y7S9Yf0Q1fQ2WQ9U!uI2!x4&vQ9F!s/$tQ8uQ9RQ!v74EO2S9ZO1S9[!v7&[f;!sl'Q9WQ!t4/[!sF2!t4&yQ9E!s/$wQ8x!vk]!%y\+3]!vLK\!t='|Q3b!vB7]!}i%e!#6<$ef[O3S9^!xfb!%t8I!%bl&!%s]P!#6i-Q3a!#nP2!#6g2e!uM,_!w\0|Q9D!s/$zQ8{Q9NQ9Of0Q8kfbfW!xO,PQ!~b%j!s=/!sh%92Q9C!s/$0Q91!yT8GO2S9`O1S9!tv%Q9af:!yT;a!sF2!t4&5Q9B!s/$3Q94!yThg!yTKb!yT-i!yT7cQ!yB~!yB2L!yBdh!yB:Q!y0197Q9AQ8SQ6HQ96!#?J-aQ1nO2fafV!#5q~!$,V-7b!#BJT!$+V$Uf1!#o?2!|%3a!uB1!ut&:Q9@!s/$8Q99!z-hl!z-Kd!z--n!z-7e!z-~!z-3T!z-dm!z-J<Q9?!z-$mQ9;!#48'!#LG$kO2f`fU!#4?36H!s=/!so&>Q7l!so$vQ9=!#`RC6y!#_:;6v!#c6'2ug01NNS9fg01O4O2O4!#We'!s$7!#N=-g01OZS9gQ4cff!#W{/!%Oc&c!#X'0Q8n!s/'s!s/'mQ!#XF08~!s/'rQ!#Ww08}!#Wi+!#WXI9hQ5>O2S9i!#yF$9iQ!&Nm,!#PT&9gQ9hQ5@O2S9!$#=%9!%p4'!sO6CO2S9k!sO&k!x3$!sO9FO2S9l!sO&l!sx>GO2S9!#{:%9m!sO>HO2S9n!sO&n!sO>IO2S9!%n^%9o!tr>JO2S9p!sO&p!sx>KO2S9q!sO&q!sO>LO2S9r!sO&rQ!&P?&!sO5MO2S9!#Hr$Q9s!sx>NO2S9t!sO&t!uC>OO2S9u!sO&u!sx'!#\c&!s$7S9veQ9veg01P^Q9hQ4UQ8_!$@L$O2S9wQ8b!$@Z%5>Q1]!#\J$!s=0@Q3@!s=6CQ1k!s=6F!sT9G!s=9H!s=9I!t&9J!sT9K!s=9LQ1n!s=6M!sT9N!tA9O!sT%2[Q9wO1S9x!}O;O3S9yO2S9zeQ9zQ1JQ7leQ7leg01QgQ4cfg!#3I/!%<[&!#dN&!#3Q%Q9U!s/'!#cX%Q9TQ!#3l09!#3R&9!#dB&!s7+!%]s&`!#3IJQ9xO2S9{eQ9{Q8Sg01S0S9|Q1ufiQ4cfh!u'0!%]_&e!u31!#D`%f!#NG%}O1S9~!sA3EO2S:0O1S:!#f2&9}!ur2!sR+GO2S:2O1S:3!sA&:0!u{2:2!ur,!#6+I:4Q8bg01T8S:5Q2vQ5hQ4XO4S:6O4S:7Q1TQ!uq'!sR$Q!sM&f!%Y8&!$ww%3S:8!s`&9O4S::!s`?V!s`2;!s`&<O4S:=!s`?YQ1PQ6AO3S:>!s[&?O4S:@!s[?]!t=2A!s`&BO4S:C!s`?`Q1PQ5iO3S:D!s[&EO4S:F!s[<j!sM&GO4S:H!sM>2wO4S:IO4S:J!#ba$:KO2S:LO2S:MO2S:NO2S:OO2S:P!#bH$!#5N$1pfg!$$x%!s8$pfg!$%`$6_O2!#Cdf!#xAF@!#A{V!&I|&Q8D!#FD;fh!#dl$hf^!#H`c!#ch,!#z8@=Q2r!#z8,!uJO9LQ1fQ8B!wD%!#Hh<h!uJ1!#B4%!x?&Q67Q:4!$-v$:Q!xK0Q:Q!xL,O2eg01U>S:R!sV$hO2eQ2vp-0g01VCS:S!yv&:6O3g01V`S:T!z<'g01WdS:U!sI-S:VO4Q!ss%:VO2n!&#e&20101eQ:7eQ8SQ::Q:P!$&j%9~Q!#am&!to&!#4P$g!#5?$:WO1S:X!%'n+!$H['012>!{',9~!uW+9~!sT2!#S~-:XQ3@O2Q:Xf>!x~eV!#JGI!$;V1!%-2':Y!$9S$!yARS:!&Xv%Q9X!}i&1!uj2!#M15:[!#VG':X!uy2O4!vX'!$5_%9~!$5_$!yj5SO2S:\!$5L0:\!wg4e!xu'8!yj+Q!ye,9O3Q!y`,Q!y[,9O3S:]!y[,]!y[6:!y[%=Q:O!y[&:1!y[<EO2S:^O1S:_!y[D:1!uH,1!y[?_!y[&_f=!#N5':ZQ!w$/_!sF2!w$%:1!w$+:1!w$;VO2S:`!w$2`!w$=;!w$7<!w$;<O3S:a!w$,a!w$6=!w$%@Q:N!}]'}!w$3:WQ6A!}F=}!}F,}!sO,Q9\Q!#b/&g!#b/$gf]O3S:b!}Bb!#TcK!}B$3!$6m&6AO2S:cO3S:d!#7[\!&Vh&Q3a!ub,!#7c=g!un,e!}70}!}7,}!y5;YO2S:f!y52f!wS/!y0+>!y07?!y0;?O3S:g!y0,g!y06@!y0%CQ:M!}2'3!}2<GO2S:hO1S:i!}2E3!uC,3!}2?i!}2&i!#kq+!}23i!sF2!}2&3!}2,3!v{;]O2S:j!v{2j!}2=A!w$7B!w$;BO3S:k!w$,k!w$6C!w$%FQ:L!w$'0!}24^!$E<$!vi:!$[=+:0!sO,Q9bQ9cQ!|x~!|x8LQ8!yo$l!|mgh!uE,!#^s5!|[1:0!x^,0!x^;`O2S:m!x^2m!v|/!xY+D!xY7E!xY;EO3S:n!xY,n!xY6F!xY%HQ:!%dq%Q:2!xY4!ui-O2S:o!x\4!s=$p!sU'2!sU,S:qQ9dQ9e!xb+S:r!xe~!xe0T!xe&s!xe0S:t!xhZ!wZ-S:u!xk>S:v!xn&2!xE$S:w!xq$2O1S:x!xt9dO2S:y!sU&z!xw,y!wB1{!xz'5j!xz7G!xz;GO3S:|!xz,|!xz6H!xz%JQ7l!xz3:o!u&,5iO2S:}Q!&>B%1XAS:~Q1ufjQ1Lf0O1g01YAg01YaQ5!$R6$O1S;0O4Q2wO3!#351TQ:pQ:q!#^G$!s|'Q!sw%iQ1L!vT$!$qG$2wO3S;1O2!yTZ!$l7F:t!$keQ:u!~f1f0fgf]O!sW%6!vo$}Q;1!#i^C!#QXF?O!$NKA:}!#j0&g01Z>!xv&2Q1|Q:rQ:vQ6Gg01[MS;2!%2g+|!z'&!%QK%!xM$;3Q6O!#^[%;2Q6BQ1fg01[g!%Qz37@!${?%7`O<!u\a:Y!u\I;!$Pv'S;4O4Q!'%a':hQ!'%K/Q:hQ7XO!%Q5$Ff1g01\I!{/'pfh!#>]$;5!&B~$f1O2S;6O2S;7Q1UQ;6Q1pQ;5!si$S;8O2S;9!zf%!sG25i!t2%S;:Q6MQ;7Q;9!sJ3!$QI,5iO1S;;O2S;<O2Q6PQ;7O1!$Qw@;6Q;6!$u/%;6O2Q;8Q;<!%%t9pQ!%%tDp!sS&!%~;%!&#c,1p!&#c8Q;5Q;!&1`&;5O2Q7XQ;;Q7a!%$n$f0O4Q;:!s~'!xx2!$gZC!$StW3T!$fL/S;=!#XeA:Q2kQ:sO!$Sw+!~qA!swI!$ep2!%ks$!t2'!#9eG!x'+!z\$3Wf1O!#{f&pQ3W!}M&>O!#mI&fQ3mf!s3$Uf!$eH&!'1o%!#:83Cf0!{I&3O2f!$rf%2126i2R3Hx!|[%RO2i2S2Hx!t]$S!y>%O8O4O4Q:wQ!#:V&:{!#7O;zO1Q!#85/e!#:&-5jO4!#:O4I!#:O:IO3S;?!#:O';?!#:O5Je!#x35g01]0!sw+!#on$!sz$O2S;@Q:6Q4UQ;@Q:9!s/'<!s/'?!s/'B!s/'E!s/'G!s/'IQ2[Q;@!$Tn4S;AO4S;BeQ;BQ4`Q8_!s%$!{Z$2S;CQ6ZO2S;DQ;DQ8_Q!s7$p-0f0!sM+p-0f1g01^9S;EfpQ8bQ1:Q6Z!$Z^&7Q4cfn!#kp/!#ym&k!s-&j!#k%/l!#]W$;F!$S=1l!#W:$;G!s>+;F!sg&i!sO3GO2S;H!sO,G!sO&!&+}&;H!s7&g!#kgJf1!$~U$O1f!&6-%T1si2U1kn200112?00012112T12Ui2V1a!s?&V!s?'?129!z_$VS;IQ8b!vl%Q8b!vg%Q5?Q1wO4Q21O4S;J!x&$D!sN923!sN+K!sN@7!sN+L!sN@=!sN+M!sN=SQ1PO4!%G_+S;N!s{@D!s{+O!sN=V!s{4P!s{@H!s{+Q!sN=Y!s{%!sN%R!sv@F!sN+S!sN=]!ts4T!s{@I!s{+U!sN=`!s{&|O4S;V!sv@J!sv+W!sN=d!sv/X!sv@K!sv+Y!sN@L!sN+ZQ2[Q;DO1S;[O3S;\O3S;]O3S;^O3S;_O3S;`O3S;aO3S;bO3S;cO3S;dO3S;eO3S;fO3S;gO3S;hO3S;iO3S;jO3S;kg01_>S;lfkfh!&mV%h!&Fp&Q6CfD!#>-&CO2S;m!#C6f:cO!#C6A!#E3,6A!'9$,;nQ!#I?A!$kFV!''461wO2O3S;o!ty+!#PMD;oQ:c!#j:$8<!#=b'!#J8D1T!''6,1wO2S;p!#O5';p!#^c$8A!#=?%!#JP$i!''8,;EfkQ!#8I7i!#8I/!#7#%!$#H'!&=s&:X!s/'!$cj&:W!sI&!#}^&:!#84&:!&=Z%!#}1':!s|'b!#|]K;q!#rC$;r!&=b-O2S;seQ!s&'4`Q;DQ;IQ;KQ;jQ!z_2!&<x%!z_%;mQ!y/~!y/223!y/%t!y/Ot!y/f23O2S;u!y/,u!y/X;r!&:V-O2S;veQ!s&'!w;,LQ;i!w;47!w;~!w;A7!w;%w!w;Ow!w;g7O2S;x!w;,x!w;\7!w;0yeQ!s&'!w;,MQ;h!w;4=!w;~!w;A=!w;%z!w;Oz!w;g=O2S;{!w;,{!w;\=!w;0|eQ!s&'!w;,NQ;g!#]S&X!u:$Efl!sr/!&1x$!#?d&!#\y&S;}!s\&1pQ2TQ:W!%@A$2WO2S;~Q;}!x8$!sD%!%@^&!sC$<0Q2XQ;~!#Xg'78fB!#<T%78O2S<1!#<TgY!#<TM!#mA'!#<Y'<2g01`IS<3!u3&S<4Q!'Zy%CQ2VQ1PO3S<5O1S<!&_e%fhQ1pQ6@Q2VQ2Tfh!%C,%Q1c!s2+O!''V&<7g01`jS<8!sB&S<9Q7q!#aj+1c!%Cn%S<!'k_$Q<:!%C~/S<;g01aQS<<!sP+=Q1U!tj&2S<>!st$!s7%cfj!sJ&?!yn%<?!#j^%!st'@g01b8S<A!sP+BQ<5!uf'Tfk!%Ei%P!u:,Cg01b^S<D!sC&S<E!sY,1cfl!s<$fl!sX,FQ2T!s=&S<G!sM&m!s6&HQ1CQ<3Q1pfn!#NF$<I!tC%!w$'Q1pfo!sA&J!w3/Q<J!w4,!s3,!tG'Q<8!s;'!w'2Q1pfp!sx&K!tV&L!w6&L!w60Q<<Q!sI&Q!vy1Q1pfq!sj&M!sj&N!w+&N!w+0Q<AQ!sI&!vz/Q1pfr!sg&O!w,3Q<DQ!s<'!v{-Q1pfs!sZ&!%L2$Q<!sZ,2TQ!s<'!sT+t!sT$!s;+<3fuQ1dO2S<Q!{?,1d!{?&RO1!{<&v!w/&1dQ2Tfv!%Gt%Q1c!s2+!xN,SQ<8!s=&S<!'Za%!s4&U!{B0w!s<&V!w2&V!%Hs/S<WQ<<!sK+X!so$!th$!#Zi$!s4%cfx!sG&Y!w4&Y!{:2ZQ<A!sK+[Q<R!{5,yQ!'uz'!sT'\Q<D!s>&S<]!sT,1cfz!s<$fz!sS,^Q2T!s=&S<!&XS$cf{!s6&`Q1Cf5Q2uQ9fg01cDS<a!v$'O2Q<UeO1S<bQ!#s:%Uf0!sA&S<cf=!s^%Q!sY%!{<&7qeS<dO1S<e!vf+f8!v[$f8!sK&S<ffEQ!sL%g!sL,@!sL%@!sL+hQ7pQ7rQ7sQ7uQ7hQ7jQ7nQ7oQ7vQ7wQ7xQ7yQ7~Q80Q81Q82Q7zQ7{Q7|Q7}Q83Q84Q85Q!%L<'!s%84UQ2\g01ceS<ig01dQS<j!%'#$e:S<k!s1&c!s-%fD!$5t&<lg01fbS<m!sl$xO2S<nO3S<oQ!sf$Q!s?%1~O2S<p!s:1}O2Q!t$$Q<l!s:'!#:V%2S<qO3S<r!#H_$S<sg01gKS<tQ!te'h7S<u!s1&`Q!$,=&<v!sp'yO2S<wO3S<x!tE04!s?$y!s:'n!s/'!tW14vO2S<zO3S<{!u+1zO2S<|Q!tJ$Q<vQ<q!tp%}!#J\&g01iIS<~!x+$=0!vy%Q<i!sm'!v8+z!t#021O2S=1Q!uj'Q!ub'Q!u7,!u+'=1!u+4pO3Q!tR,Q!tM'2!tM&!s/,0!s/4!sJ~!#>X&O3!s$AS=3!#jg+!%OH$!s+4!%Sq$9O2f9!%Sq+f4!s2-2!sP&!s8&f9!sZ&7O2O4O4f!t&1!sL'5!sL&6O2O4f3!sj:8!sj%O4S=4!#lWC!s=8g01j5S=5!#FnU!#U:$dO2S=6!&Lz/O!#~oI!%V-%4O2S=7Q6=!#F~$g01jYS=8!yi$6!sK'6O2O3!s3'@O2S=9!#lZ+8S=:!tA,!#oNl!&HG%!tC%gO2S=;!#I>G=;!%-t3!'ve&O3S=!#IK+S==!u-D!s=9!wxW=<!wm2S=>!$'aN=7Q3BO3!wp+Q!wk&<Q8:O3Q=;O3S=!#y>&O8!wX~!wX%ZO2S=@!wXI@Q2kQ!w@-!w=[!vOJ!{6-!vD,2mO3Q=@!zv-!tTC!%_rb4OO2S=AQ:YO3S=B!vZ-!zN&2S=C!#QQM=CQ8!xT$DQ2rQ=A!vmL!u?W!t~%=7!tnO7!'s:$=E!tn~!tn+!t3%!v^I!vP&7!z?M!st@9!&\k1!#|=@!yFGmQ6~O3S=FQ!%d3-!s:%G!wIOGQ!$QS&!s7&F!#XZ&X!#}61!s$,S=H!s/%!#}IFi2W4__x!s:%Wi2X4__x!sB%Xi2Y4__x5!s4$Yi2Z4__x6!s4$Zi2[4__x7!s4$[i2\4__x8!s4$\i2]4__x!#u5$!&1O$!s%:<Rg01k<S=I!#M=%!#LO$4!#LO'f9O2f5!#L?,=JQ<fQ<5Q!sY'S=K!#QA+6!#Mh$!#Q>&f4O2f:O2S=L!#NG'!#HT'9!#HT$9!#IG&!sn'f8!sf,5O2f;!#Ql,!%g+':!#WG,7!#LZ$1pf7Q1s!t@%O!%gX,;!sR-9!sR+9!+#a$;!sR1:!s<%!sM0!sy-!tn$<Q!+D6'!sI&2WO2S=M!sg%!s3%!#RM%1pQ=N!$G^,1pQ=M!yS%!$&D-!s+>S=O!sA8!$&w'!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]f0fAfGfN!#}0$p+01MQ2GO2O1f@!s4$p+01NfHfOfFf>fMf=fTf]f^f{p+01BOBS=P!#[S$!s+$D!s+$E!s+$F!s+$G!s+$!'[g$I!s+$J!s+$!%~d$L!s+$M!s+$N!s+$Oi2^2H!#\O$^i2_2H!%jP$_i2`3H!%i7%`i2a2r!|O%ai2b2q!s2%bi2c3H1!sX%ci2d3H!%iE%di2e3H!%id%e!sk'f3H!%jC%fi2g2r!tE%gi2h2q!s2%hi2i2H!%kE$ii2j2H!%kc$ji2k2H!uk%k!to'l2H!t<%li2m1r!s1$m!s+$;i2n2H!tL%ni2o2H!u?%oi2p2H!tQ%!+2$$!%'%$:O:Q:Xg01kYS=QQ:W!$Ht$pQ:XQ!$I1'X!s;$!#r79;qQ5S!#Tj$!&G2/O2S=ReQ!s&'!#ci+OQ;f!#g~3D!#g~~!#g~?DO2O3S=S!#7@NS!#g~fDO2S=T!}a,T!#g~[D!#g~-=UeQ!s&'!w;,PQ;e!#g~&_Q!#gT2^!#\v$!#3D$V!#gT'!#gB$=V!#gB0<1Q<2Q<4Q<7Q<9Q<;Q<=Q<@Q<BQ<CQ<EQ<FQ!#b+$!#az1EO2S=!#hg%!#az1!sA$X!#az/=X!#7C&1c!s3,!#az-!s;&!#az8!sx$Y!#a6$=ZO2Q1UQ=Z!sl&!sj'<Q!sI&!#az8!sj$[!sj&!'o~%=\!#az3!sI&!#az5!sg$]!#`s%!#az/!s<'!#az4!sZ$!wW&=^!#az-!s<'1!#az,E!#az-QQ<SQ<TQ<WQ<XQ<ZQ<[Q<\Q<]Q<^Q!#^U$<`!s+$bQ<cQ<eQ<fQ<gQ!#\r~!#\r+!#UZ,!#SjD!#Q=D!#OW\!#NiSK!#Ni$!#NP6!#BMN!#BE$!#B=$!#B5$!#B,$!#A}$!#Au$!#AmD!#A;$!#A/1EO2Q!#@v,!#=MlQ!#<dr!s+$!#9r$!%;f$`!s+$a!s+$!$Xr$c!s+$d!s+$e!sJ-!+Ej$g!s+$!+D+$i!s+$j!s+$k!sz-l!s+$!#;X%!s+$n!s+$o!s+$!#;F3_Q=QQ:^!#;A'_!#;A+_!#;ABV!#;A9_eQ!s&'!#7++QQ;d!#;A3H!#;A~!#;A?H!#;A$`!#;AN`!#;AfHO2S=a!#;A+a!#;A[H!#;A/beQ!s&'!w;,RQ;c!#;A&WQ!#|A:2!#|<,!wi%gQ1rQ:W!wb&C!wb_!+CxB!$o_$!+:xK!vo&3G!v^&3F!v^%!+:i-f0fh!v^-!$s4$!{=+W!{=CY!{=,!v{'ceQ!s&'!v{,SQ;b!{84F!{8~!{8AF!{8%d!{8Od!{8gFO2S=e!{8,e!{8\F!w;0feQ!s&'!w;,TQ;a!{8'i!#CS3h!#CS-g!#CS2g!#CSiGO2S=h!#CS7!sA$i!#CS0i!#CS-i!#CS6i!#CS=!sx$!$%?%=!%HA%=k!#CS4j!#CS=!sj$!$${%=m!#CS%m!#CS4l!#CS:!sg$n!#CS7n!#CS:!sZ$o!#CS%o!#CS/o!#CS4!sT$p!#CV~!#CVn!#uO+s!#uU,!#vx4{Q<|!#re$!#uJ,q!s/'w!sD&!#u%%O2S=q!#sx<q!s/4!sJ~!#u4J!#FU~!#FU~S!#FU~!#FUgG!#FU~!#FU~!#FU~!#FUKiQ=QQ:h!#FU'!&GJ+:i!#>>B]!#FU9reQ!s&'!#:-+UQ;`!#>C3I!#>C~!#>C?I!#>C$s!#>CNs!#>CfIO2S=t!#>C+t!#>C[I!#>C/ueQ!s&'!w;,VQ;_!#>C&^Q!$Cp;|!$Ck,=v!#FX-^Q1|Q7Xf!$oj&7XO2S=wQ;4!wpY!+_+B!%,U$!#FcSP!#Fc&O!$~H$!#FcA^!{K,^!{KC`!{K-!vF$S=xeQ!s&'!w1,WQ;^!{F4J!{F~!{FAJ!{F%y!{FOy!{FgJO2S=!%&z+=z!{F\J!{F0{eQ!s&'!w;,XQ;]!{F'hQ!zy1h!zy+!zn_!+bMA!%/^$!znTXQ1fQ;>!zfC!'Gi+!#7H%!zf>d!zf5|eQ!s&'!vQ,YQ;\!zf4K!zf~!zf18@!zPN8@!zPgKO2S=!%E~+=}!zP\K!zP0~eQ!s&'!v},ZQ;[!v}4L!~e~!~eAL!~e$>0!w;N>0!w;gLO2S>!%M~+>1!w;\L!w;/>2eQ!s&'8N!w;%!&R{Fg01m5S>3fkQ;qQ!$nB$;JQ;kO3S>4O3S>5eQ>5Q2uQ2]!$n7$>6Q>4O2Q1DQ>6g01n;S>7Q1ug01oBS>8Q5KQ2wQ4UQ2v!s/,4X!s8<4X!xb$v!#JK-S>9Q4UQ1;Q8`O1g020^S>:Q5A!$yC%!s>%Q>:Q5D!s95P!s95S!s94!&KT&1S>;!sT3V!sT2!sG4Y!t05[!s95]!smC`!sZ5b!s95d!s95l!s95nO1Q2[!s9'!$DFE><g021cS>=Q40Q8cQ9yg022oS>>Q!$m@'!+I}&!%k]&!+K>0h!$S}$>?!$~c1h!#qA$>@!s>+>?!sg&!++v,;5!sE,@!sE&!$m}&;5!s7&c!$mc=O2Q;AO5O7Q!zj%AdQ>Ag023Op,2fxQ1uQ!zN%>9Q><!uY%Q;A!%%$2!$ou'g!u;0i!uS&B!uS2i!uS&C!u4,B!v<8i!#W<$>D!sO,!%}t1Q>D!un,!u]<S>EQ4l!$pC$Q40Q42flQ49g024ZQ5nQ4UQ8`Q4u!#]1$!s4&rQ4G!s4,uQ1z!s40{!s40|!s40}!s40~!s4/20!s401!s4+5?!s/'l!s/'[!s/'b!s/'!ty-4!tO04!tO04!tO04!tO05!tO,!s~+4uQ52!sK03!sK,[!s=-5!sK06!s407!sY,A!s=-9!sK0:!s40;!s40<!s40=!}D%!}A$3!s$aS>FQ4Ug025cS>Gg026i!+HQ&|Q5bO4Q2[Q>GO1O3S>HQ1xQ5O!tZ%!%|i2!,@`R!s%~!s%:8O1!s$SS>I!sKE!s$9S>J!&]A&!&#u1!vI%>JO1S>KO1S>L!&$,8!vp->K!s{'MO1S>N!&$G7!sn8G!s=9H!s=9IQ!t&8J!sT9K!s=9LQ1GQ!vW$!&$L6!sY8N!tF9O!sT81y!va'M!v2%O!sJ6!#jj%!sB8z!s=9{!s=9|!s=9}!s=9~!s=820!s=9!to94v!s=9w!s=9x!s=9y!s=9!us94!us94!us94!us94!us95!us95!us952!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=%!&0v>!s$cQ4UQ:5Q5h!s/&:8!s/';!s/'>!s/'A!s/'D!s\'j!s/,2[Q:5!#8h$P!t15!%Et$:5O2S>QQ!&&+$!tE%5j!#9M%QO1O3Q>P!sU&;DQ8`O2S>RQ8b!s4%Q;ZQ5!&4t%!s=0YQ5l!s=6WQ5d!s=6V!#:i$!s=3UQ5`!s=6T!&n#0!sB0SQ5]!s=6RQ5[!s=6QQ5Y!s=6P!t/>OQ5V!s=6N!sY>MQ5S!s=6LQ5P!s=6KQ5D!s=6JQ5A!w]&R!#?=E9S>SQ8QfmQ2uQ8_g027oS>TQ2]!&xR$2S>UQ8bQ!s9,Q!sW$O4S>V!#OG%Ug0298!#Go+2w!#Gr%!#JS,Q!#JN$>E!#H]%S>WQ!&y^&8Q>VO3dQ2xQ2uQ1:Q42O2f6f5f4f3f2Q6<Q>6Q>4!s+$3fnQ4cfl!%9a/!#Hz&!#KO&!%Ir&!#H1$j!#Hr%X!#A#$!s>/EO2S>!#Nf&CQ>!%:9%!#I[1j!#Hr%!&x++>YQ!#IC0>!&:a&e!%:6K>[!+`S$q1lpB012qf1Q>7!ve7WO7f0O6ONQ!,%L/2:9S>\Q>[g02;>Q>SO1S>]f0!$Q5$!+{K&Q!+{F$2<Bg02=JQ8cg02>RO2Q>!&H1$4XO3S>^Q1!+t},n!+t}3m!tA%?US>_Q1ufmQ>[Q>!zn$7Q1ufn!+wu'lQ42fmQ!,&n467!tz%@Y!tz&`O2O1g02A[S>aQ>[fmg02Bb!sD&bO!+xB&!#zV$i2r1R!vH$rO2!v$/Q>\Q4cfm!y%0l!s-&j!y11!x@&k!y%&c!y%2k!y%&d!xX,c!yj8k!y%&e!sO,d!yR2>e!y:,!y%KfQ!x/0!w\2o!w\8Q!wW%nQ>f!wW/o!wC+mQ42fn!wW:fQ!wM%Q>aQ>ffnQ!w>4!w9%Q!+}l4p!st+nQ41fo!t034[Q4;foQ1LQ!%TO$=Q1|fhO!+}c<gO!+}c5iO!+}c5hO!+}c;hO!+}c5!sk3RQ1LfkO!+}c8p!+}cLf0!zB0o!zB0n!zJ2k!yY0m!zB&g!zB2m!zB&h!yq,!#YO&j!sO3!zB$i!sO,!#WK&!{T'>!#5h,!zBKj!zB@q!zB?pQ>j!zB/q!x|+oQ42fp!zB:j!zB/jfp!zB5!w$,p!w$0o!s-&m!w01Q2>Q<I!vv/=W!s4+<I!wU5=!w3,=W!w32=!vs-!vbKkQ>]f1!vb51E!,?B$Q1Efr!vh?qQ>k!vh/r!vT+pQ42fq!vh11!vh'k!vh/kfq!vh3!}|6t!sl+rQ41fs!}|9sQ1LQ=j!}|+l!}|>k!}|7m!}|7l!}|=l!}|7m!}|7o!}|:t!}|P!yt%r!yt0q!y|2n!yt-K!yt0!#?%+<K!sS&m!sE-j!yt,!#>w&!zh'=!#:?&k!&RIK>]f3!yq86!yq'u!yq?tQ4cfs!u_0!&`Q&p!ug1!u_$M!u_0!':#+<M!v45=l!u_,[!u~2=l!up,!|UKl!{i/u!zS+sQ42ft!zg14!{i'l!{i/lft!{i4!vV57!vV'v!vV?uQ4cft!vV0!&dL%!y?+p!vV-O!vV0]!vV,O!w'5=n!vV,]!vu2=n!vg,!vVKm!vV/v!vB+tQ42fu!vV15!vV'm!vV/mfu!vV1!#3?5x!sj+vQ41fw!#3?8wQ1LQ=p!#3?'p!#3?=o!#3?6q!#3?6p!#3?<p!#3?6q!#3?6s!#3?9xf1O2S>n!#3BK!ye29!ye$!sf2!y_-xQ4cfw!y_0v!s-&t!yo1!#>#%u!#>h%oO1!s>3EO2S>p!#>?+!#4Y&r!sO3GO2S>q!sO,!~I'!zy&Q>!{&-!y}Kr!y}/y!xi+wQ42fx!x}18!y}'r!y}/rfx!y}2!vC+yQ4cfx!vC0w!s-&u!vK1!uZ&v!vC&s!vC2v!vC&t!ur,s!w+8v!vC&u!sO,t!vl2>u!vT,!vCKv!vC/z!v/+xQ42fy!vC19!vC'v!vC/vfy!vC/!}@6|!sh+zQ41f{!}@9{!#~V$fx!u^&w!}J+t!}J>s!}J7u!}J7t!}J=t!}J7u!}J7w!}J:|!#=cP!yY${Q4cfz!yY0y!ya2v!xp0x!yY&x!yY2x!yY&y!y0,x!sg&u!sO,!vo%!sE%!t6'!za'>!t?'s!#=|L!yL,}!x:+{Q42f|!xN1<Q!'Q%'{!uc0z!s-&x!uk1!uK&y!uc&z!uc2y!uc&{!uD,z!vL8y!y^&|!sO,{!v42>|!u~,!|>K}!{b/}f|!{b1!v-$~!ur+|Q42f}!sD$S>!s=,=Q4:Q4;f}!$/1%1pfz!t|%?0!$7O&!{a%v!{a-S?1!&3E'!t7'!s{0!w-+|!w-0!ul'y!w61!vE&z!w-%?2!w-2z!w-%?3!s>+?2!wo5?0!sE,3!wM2?0!w5,!v|J?4!'^=$!v|$?4f}Q>H!v|2p+01@!uk+}Q42f~!w#%?!z2,>!w#&~!w#,{!w#&!+c>$S?7!w&+wO2S?8!t5+!}z%ef0O1Q?1Q45!uB$7!vn$!tO'A!t8+~Q42!ta&!{[/?!tO%!s@%!$Gq%!t<%x!x@-!$G}$f0Q?6Q7BQ?6!+5=$!u],!uI;?6O1Q!u&-Q43Q44Q6<Q1:Q42!s+$!sl'C!si'!u/$f0p+01B!t|1A!t|,B!#7+%~!vM$!u++z!u+3=f1Q41f0!t~/B!t8/@Q41!vI&!t9/@!t9,A!t9&}!t91y!#8<-4]Q4^!uN':!uN0E!t</C!t<&D!xy&9!t?+Cf0!t>&D!t>%!tI%!x{%:!tD+|O2O3S?;!uZ4[!uZ1D!tD/B!tD&C!uZ1B!#:p$!s@%!tB+@!u]1{!u]-g02Ce!#;|1p+01F!t;/D!t;&E!t;10!t;,E!t;,B!t;1}!#<0=|!#<06~!#<06}!#<0<}!#<06~!#<05!wD$!#<38!uh$!#<6JfCQ8S!x{/!xa/Q4[Q!x9+!tO,1EfCQ4>O2Q1Lf{O1O3S?<!sE3A!sE%!uG$S?=!sE3D!sE%!vS$S?>!sE3FO2Q4HO3S??!sA3J!s`0@!sE3M!tF0A!sE3Q!sE$!y^$!sH%B!v_01EfE!#P4%!v,$!ve5S?CO2S?DO2S?EO2S?FO2S?!{l$HO2S?IO2f0Q8SQ?<Q?Ig02D?S?J!tO+1OQ4SeS?KO2S?L!#9a'!{d&!#9d+!{}&!s1'!$:q&!'$5/!xr$!#9m%!#Tm/!sA+!to$N!#9Q+!#Tz&}!#9p,:!sE,N!sE&!#=e%Q?:!s7&{!#9pLOg02D]S?PQ>FQ?!'}K$1!y?&f?Q?KO!+x~$:!yS'2O!$nt$:Q!v-$!yg%!#4Y%!xV%!s0$DQ1:f0!xI+!#3_$!sp,|O1O2S?QQ1EfD!z[$f0O6i2s1ApB212s!wY$=Q?HQ!wT/FQ1AQ4@!-bZ+4@!-bZ$?R!wn%SO2S?!'l\&?OQ!uN&S!uN,}!uN%S!uN/}!t\%U!uQ,T!~<,!uQ+~!uQ3!zU+!uT%S?V!sy,~!sy%W!uW&A!uW%!uR->Q?G!uR6C!uR-C!uR&X!uR%YO2S?Z!uR4Y!uR,|!uR%YO1Q?Q!uC,Z!}7+!uC,}!wn4~!u@/[Q?U!u1&D!u14?Q?F!u15!%y<'!-g>'!%G$&!u;$\!u;%]O2S?^!u;4]!u;&4Hf?Q?]!wc+4!}[$_!uB,^Q4H!u>+4H!u:/4H!y~+?_!u3&F!u34@Q?E!u30S!tg%`O2S?a!tg4`!v|4`!v|2a!v|:!vb/J!tU4AQ?D!xm6L!xm-L!vX&b!to%cO2S?d!to4c!{A4cO1Q!{2/d!{2:?VQ!z^+M!to4BQ?C!to6P!to-P!to&e!to%fO2S?g!to4f!to+!|>&f?Q?f!}5-!|U'!#3`,g!|l/!u++!#<3%Q!};4B!#3i5!#<`&2!uX&Q!uX/f;!&N}2O4i2t3Hms!sG$!-Sl$:!s25i2u4__r!$nR$u!tA$ti2v4Hinv!s4$v!&Wk$n211100001012!s/$0!#L2$:i2w3Hfr!s3$w!sSEx2H!#|L$x!sRC!#>_%!sL&0!sL-!--@$i2y1!$pN$yi2z5Hacc!uc%zi2{4Hac!uK%{i2|4Hso!$pO$|i2}3Hf!$q@$}i2~3Hv!s3%~i305Hpin!sk$30i314Hsc0!s4$1i323Hs!sx$32Q4:!wA+:Q42!s3/!#Y+3d!#@^'bQ1Lg02EaO1fc!#D+3:Q4;fc!#Gr%`!#C~0\!#C~7!-#g$!-uD$f[O!#C'/!sB$?R!sB%!-+,6?X!sB%\!sB7\!sB$g02G7!sE6!-un%!sa9b!tA>e!sB%!,ze$!$+g/Q4UQ4SQ?!++g$SQ1O!s8'R!s/'X!sA'!}n%V!}n-V!,}{%!sF%S!sX'b!s/'eQ!-$~6Q4XO!+10$!#[D&d!#[DLei333F64!y#$3i343A!s3&4i353A6!yN%5i363A72!s3$6i373R!sM&7i383R!sM&8i393R!sM&9i3:4Sh!sN&:i3;4Sh!sO&;i3<4Sh!sP&<i3=3RshpB013=i3>2Rs!s2$>i3?2Rf!s2$?i3@3W76!s3$@i3A3Cw!sL%Ai3B2CW!s2$Bi3C4C184!s4$Ci3D4C1!s[&Di3E4C288!s4$Ei3F4C32!s4%Fi3G4C31!v7$3Gi3H4C28!}x$3Hi3I4C32!s4%Ii3J4C30!t0%Ji3K4C4!~J%3Ki3L4C29!t>%Li3M4C26!sP%Mi3N2ZS!s2$Ni3O3AmF!s3$Oi3P3Am!s@%Pi3Q2D!s2%Qi3R3HOD!s3$Ri3S3H!uh&Si3T2H!uh%Ti3U2HP!s2$Ui3V2HZ!s2$Vi3W3HSa!s3$Wi3X2H!s}%Xi3Y3HFA!s3$Yi3Z3H19!s3$Zi3[3H1!uB%[i3\2H!s?%\i3]2!tW&]i3^2!tV&^i3_1!tU%_i3`3PUT!s3$`i3a2Z!tb%ai3b1!tH%bi3c2!tG&cpB012ri3d1M!s7$di3e3RNG!s3$eo").
Qed.

(** out() refused: left (s3) to frame 392, ret = Z_BUF_ERROR in s8 / s3, s6 = strm, to inf_leave (zlib 1.4) *)
Lemma ll_or_stop : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA ZP left rc : Z),
  getr R 10 = zw rc -> rc <> 0 -> 0 <= rc < 2 ^ 64 -> getr R 9 = zw FA -> getr R 19 = zw left ->
  getr R 26 = zw ZP -> 0 < FA < 2 ^ 59 -> 0 <= left < 2 ^ 63 -> 0 < ZP < 2 ^ 47 ->
  (forall x : word, FA + 392 <= bv_unsigned x < FA + 400 -> M x <> None) -> rng RNG FA 472 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw ll_OR) M s6a_rom)
                (mkst R' (zw pcb_leave) (wbytes M (zw (FA + 392)) (Z_to_le_bytes 8 left)) s6a_rom)
    /\ getr R' 19 = zw (-5) /\ getr R' 24 = zw (-5) /\ getr R' 22 = zw ZP
    /\ (forall q, reg_in q [19; 22; 24]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA ZP left rc H10 Hrc Hr H9 H19 H26 HFA Hl HZ WF Rf. unfold ll_OR, pcb_leave. symex_pc_lit.
  symexF_open s6a_segs llL_C 10%nat [true] (@nil (option expr))
    [(10, EVar 34%nat); (9, EVar 32%nat); (19, EVar 33%nat); (26, EVar 35%nat)]
    [(32%nat, 2^59); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 2^48)] NoRegions [FA; left; rc; ZP] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1a68))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LOS" G end.
  exists R'. split; [hms Hms|].
  split; [symex_reg HR (19%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (24%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A; reflexivity | fr_done Hfr].
Qed.

(** out() took the window: put = window (s6), s6 = strm, s10 = in(), to the store (zlib 1.4) *)
Lemma ll_or_go : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA ZP W : Z),
  getr R 10 = zw 0 -> getr R 22 = zw W -> getr R 26 = zw ZP -> getr R 9 = zw FA ->
  0 <= W < 2 ^ 63 -> 0 < ZP < 2 ^ 47 -> 0 < FA < 2 ^ 59 ->
  cell s6a_segs M (FA + 400) 8 AddrA.f_ib_in -> rng RNG FA 472 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw ll_OR) M s6a_rom) (mkst R' (zw ll_S) M s6a_rom)
    /\ getr R' 13 = zw W /\ getr R' 22 = zw ZP /\ getr R' 26 = zw AddrA.f_ib_in
    /\ (forall q, reg_in q [13; 22; 26]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA ZP W H10 H22 H26 H9 HW HZ HFA C400 Rf. unfold ll_OR, ll_S. symex_pc_lit.
  symexF_open s6a_segs llS_C 10%nat [false] [RVal (EVar 35%nat)]
    [(10, ELit 0); (22, EVar 32%nat); (26, EVar 33%nat); (9, EVar 34%nat)]
    [(32%nat, 2^63); (33%nat, 2^48); (34%nat, 2^59); (35%nat, 2^60)] NoRegions [W; ZP; FA; AddrA.f_ib_in]
    NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1a68))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LOG" G end.
  exists R'. split; [hms Hms|].
  split; [symex_reg HR (13%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity | fr_done Hfr].
Qed.
End FXG.
