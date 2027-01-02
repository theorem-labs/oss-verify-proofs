(* ZIB_A, arm group LEN (g-residue,           ): what LEN does with a symbol that is not a length, on the dsl ASan image
   (the ASan twins of J6BP/IbA_LenLit1p's ll_eob / ll_bad), in the footprint form, from the op dispatch ls_E (+0x1974;
   a0 = op, s6 = left, s9 = val):
   - ll_eob: op & 32 (end of block): s9 = in_desc (frame 392), mode := TYPE (frame 56) behind the shadow check of
     &mode (frame 368), to the dispatch;
   - ll_bad: op & 64 (invalid code): strm->msg := "invalid literal/length code" (.str.9) behind the shadow check of
     &msg (frame 184 / 192), the shadow check of &mode, then +0x370: mode := BAD (frame 256), to the dispatch.
   zlib 1.4 (unit-d           , paths by                      from ls_E = + 0x1928: FTFT and FFTFTT): the dispatch
   at ls_E first reloads s6 (frame 264 = ZP), a2 (frame 296 = W + put) and s10 (frame 400 = in()); then
   - ll_eob (+ 0x1ac0): mode := TYPE (frame 64) behind the shadow check of &mode (frame 360 / 368), `j + 0x364`;
   - ll_bad (+ 0x1adc): strm->msg := .str.9 behind the shadow check of &msg (frame 192 / 200), the shadow check of
     &mode, then + 0x2008: mode := BAD (frame 272), `j + 0x364`;
   and the head from + 0x364: the shadow byte of mode again, `sd s3,392(s1)` (left to FA + 392) at + 0x374, the
   dispatch pcb_disp = + 0x378. No s9 load any more (s9 = SHB at 1.4); CP's frame cell is not read. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbA_DistPre IbA_LenFast2a IbA_LenSym2a.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_IbA_LenLit1a () := KReplay.lz_vm "#$>,C99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4LibA5ExecF9footprintI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!tAG1I!uQ=Z00!t_25Logic2eq00C8!wDT8PropExec4getrK!w=D1!w=>Z!vp/!tj-4True01C!t'@4BvWf!yUV2E1:SymEx2Expr2zw!v=83and00C56Stdlib6ZArith6BinInt1Z2lt!uN@1!s`<3pow!sC<6modulo!tE>e!sB<4landC!uB8not!xr9or!uZ>3addC;!}UUD17b3DUA3Tr27LayoutA8amem_rng!wwY6MemRel4cellC<!taa3D6A6Segs6a8s6a_segsK!}i;3nat!zc4!sE21!vCdShadowA9s!s-$_ofC:!}NUZlibSpec6zmodel<InflateState3BAD!|\A;bv_unsignedK!#4oB2!#7\`3rng!z4=div!xQc4J6BA7IbLib6a?!vt+_range!uT<4list01I4!th&9micromega:ZM!s1';!t}%!tc$!#6X3!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!tg8!sp2!~a=!v>%!t[F7!t[I3!spE3!x:<8B!v<&!sH6!{'-CZ!sT$Checker_soundK!#>c:1!y1=bool!#B6-!sF81!tZA=!tZ0!sR6!{y&4find!#6hj3SHB!#:yj!#3f&apart_or!#Bj=N00!#7+@5bv_eq!#=[76eq_!}^5!wm'x00I!#7:_7mstepsF!#DBamkst!#=7m7s6a_rom!tbV7CatExec6wbytes!#HA:?!s<26BvBase=Z_to_le_!sc%!#@CW9!#E<$Tac6reg_in!#9pA2!|WB!sF-5Lists7ListDef6Forall02I!#B;X!tv%8sidecond00C!snac_denot!vTc3mkEC!#BX;app!w]dNoVal!xLd2F0!uadF0'K!x'i1K!#Pk?5Instr;branch_!sX&!#M[b4e!#;j$!sni1!v$j5!v$T!u8k6!u8j3!sn`6region!#BzG3!sJF!#@OI1!#:A75False!#3aZ!#T_-ed!#PR_<cell_read_at!#<X78!#<X$_r!#Kj<mul!#Tr<of_nat!sF<9mod_small!#@{5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!v;9!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#E~;3nat!#@f`3rdn!#RtC1!#?JRbytes_le_to_Z!#P9?!#\=<7add_0!zj>>pow_pos_nonneg!}S8!#_V$!#[P<:pow!sf&!wP69SatDivModCZ_div!sP&!sWJmod!sW1!v#@!#4VF6!#A^B1!#@n_9scs!#@oh=!t^%_o!~A$!#N?73and!t~[!t7,7pins_ok!#O0<prod!#JaW!#;E6!#Ox=!t6$!#P`<:comparison!sl>!sL/2!#9Gdvv!v~c8vb_go!#Dye8f!soj7rg!so$I!#?#f!#J-`7flat_ok!#IA<snd!t0`6sok!t/@fst!#7BJ>Riscv!sE+8store_ok!#>,<to!#>,?3sub!x<c>symex_!tZ'!#7j2Peano2l!#7h54Znat5Nat2Z6inj_le!#<8A7!#?Z%!{/d!z>&!{/W!#W<,6acc_in!ska<rng_acc_litZ!#<7<div_mod!sG<=mod_pos_boun!sMBneg!sM25!#@g$PreOmega1Z;div_0_r_ext!sL>mod!sL4!u14!#5f$e!#;b5!#i0:3!#IBC5Psatz06!sOK4!#c>=3Pol!#xWA!t_L2!u\N2!s{K5!sOK7!tLN!#g:E5!#^jf9!#c[$Sym=!#oQ+di!#:tY7!}z%F7accs_ok!sla8run_accs!#r1g;IbA_DistPre5llD_C!#4Vb4RVal!skc;entry_state!#9{;6length!vma<symexF!#kx%!#;z^9sym!u$%01!#>c`s!ut$00K!slg!tZa!uK-!#@B`3run!#A'`reg!|L]!v3+_reg!#D:dchang!#Y,Z!sn-sr_pins!uJ`5sr_i!#Cuainv!vyc4s_pc!sh`9mem!#Om^!v-+_log!#v{9x01!#]8;tra!wQb6sr_get!#7@s4ls_E!$'IjCtx6a8pcb_disp".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(* A08 speed kit step 6 (            ): lia over Z arithmetic only, the full lia as fallback. is_arithD / keep_arithD =
              's is_arithZ / keep_arith (                     ) plus the \/ case. *)
Local Ltac is_arithD T :=
  lazymatch T with
  | ?A /\ ?B => is_arithD A; is_arithD B
  | ?A \/ ?B => is_arithD A; is_arithD B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arithD :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithD T then fail else clear H
         end.
Local Ltac lia_k := first [ (keep_arithD; lia) | lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
(* A08 speed kit step 6: D6A/ShadowSym.v's sh_rd / sh_sep word for word, `lia` -> `lia_k` (text-local). *)
Local Ltac sh_rd ::=
  lazymatch goal with
  | |- exists bs, rdn ?segs ?m (zw (?x / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = 0 =>
      first [ match goal with
              | H : shz0 segs m ?P ?len |- _ => apply (sh0_rd segs m P len x H); lia_k
              end
            | match goal with
              | H : StackA.stk_shz0 segs m ?sp ?STK |- _ => apply (stk0_rd segs m sp STK x H); lia_k
              end ]
  end.
Local Ltac sh_sep ::=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= ?b \/ ?c <= ?x / 2 ^ 3 + 2147450880 =>
      first [ match goal with
              | Ha : LayoutA.amem_rng ?a ?n |- _ => apply (sh_apart_sub a n a n x b c Ha Ha); lia_k
              end
            | match goal with
              | Ha : LayoutA.amem_rng ?a ?n, Hb : LayoutA.amem_rng ?b' ?m' |- _ => apply (sh_apart_sub a n b' m' x b c Ha Hb); lia_k
              end ]
  | |- ?c <= ?x / 2 ^ 3 + 2147450880 \/ ?x / 2 ^ 3 + 2147450881 <= ?b =>
      first [ match goal with
              | Ha : LayoutA.amem_rng ?a ?n |- _ => apply (sh_apart_sub' a n a n x b c Ha Ha); lia_k
              end
            | match goal with
              | Ha : LayoutA.amem_rng ?a ?n, Hb : LayoutA.amem_rng ?b' ?m' |- _ => apply (sh_apart_sub' a n b' m' x b c Ha Hb); lia_k
              end ]
  end.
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
  first [ lia_k
        | match goal with H : lhd ?P |- _ => let A := fresh in assert (A : P) by exact H; lia_k end
        | match goal with H1 : lhd ?P1, H2 : lhd ?P2 |- _ =>
            let A := fresh in let B := fresh in assert (A : P1) by exact H1; assert (B : P2) by exact H2; lia_k end ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia_hd ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.
(* the op's bit tests *)
Local Ltac bits_side :=
  lazymatch goal with
  | |- Z.land ?o 32 <> 0 => assumption
  | |- Z.land ?o 32 = 0 => assumption
  | |- Z.land ?o 64 <> 0 => assumption
  | |- _ => idtac
  end.

(* llD_C (the dispatch as the stop) lives in IbA_DistPre since the Dist cut (G's edition 3, word for word) *)

(** the end of the block: mode := TYPE, to the dispatch *)
Lemma ll_eob : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S ZP PW op left : Z),
  getr R 9 = zw FA -> getr R 10 = zw op -> getr R 19 = zw left ->
  0 < FA < 2 ^ 59 -> 0 < S < 2 ^ 47 -> S mod 16 = 0 -> 0 < ZP < 2 ^ 47 -> 0 <= PW < 2 ^ 63 -> 0 <= left < 2 ^ 31 ->
  0 < op < 256 -> Z.land op 32 <> 0 ->
  (S + 7176 <= FA \/ FA + 472 <= S) -> LayoutA.amem_rng S 7176 -> LayoutA.amem_rng FA 472 ->
  cell s6a_segs M (FA + 264) 8 ZP -> cell s6a_segs M (FA + 296) 8 PW -> cell s6a_segs M (FA + 400) 8 AddrA.f_ib_in ->
  cell s6a_segs M (FA + 360) 8 (shadow_of (S + 8)) ->
  cell s6a_segs M (shadow_of (S + 8)) 1 0 -> cell s6a_segs M (FA + 368) 8 (S + 8) -> cell s6a_segs M (FA + 64) 8 TYPE ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  (forall x : word, FA + 392 <= bv_unsigned x < FA + 400 -> M x <> None) ->
  rng RNG FA 472 -> rng RNG S 7176 -> rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw ls_E) M s6a_rom)
                (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 TYPE)) (zw (FA + 392))
                                              (Z_to_le_bytes 8 left)) s6a_rom)
    /\ getr R' 22 = zw ZP /\ getr R' 12 = zw PW /\ getr R' 26 = zw AddrA.f_ib_in
    /\ (forall q, reg_in q [10; 11; 12; 22; 26]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA S ZP PW op left H9 H10 H19 HFA HS HSa HZ HPW Hl Hop H32 DS AmS AmF C264 C296 C400 C360 Sh8 C368
    C64 W8 W392 Rf Rs Rsh.
  pose proof (shadow_of_range (S + 8) ltac:(lia)) as R8. unfold SHB in R8.
  pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 8) AmS AmS ltac:(lia)) as A8.
  unfold ls_E, pcb_disp, TYPE in *. symex_pc_lit.
  symexF_open s6a_segs llD_C 30%nat [false; true; false; true]
    [RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0);
     RVal (EVar 39%nat); RVal (ELit 16191); RVal (ELit 0)]
    [(9, EVar 32%nat); (10, EVar 33%nat); (19, EVar 34%nat)]
    [(32%nat, 2^59); (33%nat, 256); (34%nat, 2^60); (35%nat, 2^60); (36%nat, 2^63); (37%nat, 2^60); (38%nat, 2^60);
     (39%nat, 2^60)]
    NoRegions [FA; op; left; ZP; PW; AddrA.f_ib_in; shadow_of (S + 8); S + 8] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1928))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try bits_side.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LEB" G end.
  exists R'. split; [hms Hms|].
  split; [symex_reg HR (22%bv : reg) as Q; rewrite Q; reflexivity|].
  split; [symex_reg HR (12%bv : reg) as Q; rewrite Q; reflexivity|].
  split; [symex_reg HR (26%bv : reg) as Q; rewrite Q; reflexivity | fr_done Hfr].
Qed.

(** an invalid code: strm->msg, mode := BAD, to the dispatch *)
Lemma ll_bad : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S ZP PW op left : Z),
  getr R 9 = zw FA -> getr R 10 = zw op -> getr R 19 = zw left ->
  0 < FA < 2 ^ 59 -> 0 < S < 2 ^ 47 -> S mod 16 = 0 ->
  0 < ZP < 2 ^ 47 -> ZP mod 8 = 0 -> 0 <= PW < 2 ^ 63 -> 0 <= left < 2 ^ 31 ->
  0 < op < 256 -> Z.land op 32 = 0 -> Z.land op 64 <> 0 ->
  (S + 7176 <= FA \/ FA + 472 <= S) -> (ZP + 112 <= S \/ S + 7176 <= ZP) -> (ZP + 112 <= FA \/ FA + 472 <= ZP) ->
  LayoutA.amem_rng S 7176 -> LayoutA.amem_rng ZP 112 -> LayoutA.amem_rng FA 472 ->
  cell s6a_segs M (FA + 264) 8 ZP -> cell s6a_segs M (FA + 296) 8 PW -> cell s6a_segs M (FA + 400) 8 AddrA.f_ib_in ->
  cell s6a_segs M (FA + 192) 8 (shadow_of (ZP + 48)) ->
  cell s6a_segs M (shadow_of (ZP + 48)) 1 0 -> cell s6a_segs M (FA + 200) 8 (ZP + 48) ->
  cell s6a_segs M (FA + 360) 8 (shadow_of (S + 8)) -> cell s6a_segs M (shadow_of (S + 8)) 1 0 ->
  cell s6a_segs M (FA + 368) 8 (S + 8) -> cell s6a_segs M (FA + 272) 8 BAD ->
  (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  (forall x : word, FA + 392 <= bv_unsigned x < FA + 400 -> M x <> None) ->
  rng RNG FA 472 -> rng RNG S 7176 -> rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  rng RNG ZP 112 -> rng RNG (ZP / 2 ^ 3 + 2147450880) 14 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw ls_E) M s6a_rom)
                (mkst R' (zw pcb_disp)
                      (wbytes (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrA.d_infback____str__9)) (zw (S + 8))
                                      (Z_to_le_bytes 4 BAD)) (zw (FA + 392)) (Z_to_le_bytes 8 left)) s6a_rom)
    /\ getr R' 22 = zw ZP /\ getr R' 12 = zw PW /\ getr R' 26 = zw AddrA.f_ib_in
    /\ (forall q, reg_in q [10; 11; 12; 22; 26]%bv = false -> getr R' q = getr R q).
Proof.
  ltac2:(KReplay.run1z (kr_t_IbA_LenLit1a ()) [] "#/&Fp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000g0018S1!s-$[S11g0029S12Q!s%1g002^S13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g003CS1;Q10Q11Q!sP%<O1S1=O1S1>pB1!tH%3eQ!t@$4QS1?!t7$!t/&@O1S1AQ1:O2S1Bg0056S1CQ!s%1g005TS1DQ!t@$5nS1Ef6g006oS1FQ1Ag007RS1GQ1?Q!u%%HO1S1Ig0080S1Jg008LS1KQ1AQ1IO2dO3O2g008oS1Lf5O1O3Q!t+$Q1Ef7Q!sz$Q1G!tv$!to$MO1S1NQ1JQ!sk&N!sk$S1OO2Q1Lf2!si18!si-?Q!t[%PO1S1Q!si-Q!tV&!sf+g00:3S1Rg00:NS1Sg00:jS1Tf8O2S1UQ1Sf8g00;HS1V!tl'!vd&W!t9'!vz%!s/%!sB&XO1S1Y!s2%ZO1S1[O2S1\O2O2Q1RQ!t#&Q1VQ!sm0?!uq&]O1S1^O1S1_O1S1`O2S1a!sc%D!wa%;eS1bf9!sb$!y<$cO2Q1TO3!t,$SQ1Tf9O2Q1Sf9Q!sa/Q1bf:!s\$!yM$d!s\,g00<ES1eQ1Tf!y/$fQ1Sf:!tr7!uT$gO1S1hO1S1iO1S1jO2S1k!uW+e!tP&S1l!tS&!sm+!sZ$mO2S1n!sU+!u#$;!u#%;!w-'2Q18!va%oO1S1p!uw0<aS1qf<!sR$!|0$r!uA&g00=?S1s!uf'qf=!sK$!|P$t!sK&O1g00=XS1uQ1eg00>2S1vfA!tH-2!xF'!s%/!x@&wO1S1xO1!s4%y!s/%O1S1zO2fBO2!uu$vfB!su1Z!sN,{O2fA!uE%u!sS&!tJ%xO1S1|!sl3z!sU5BQ!sM$D!sM+DQ!s|$BO2!|t$>OS1}fD!sb$Q!s0%|!s0%G!sO$g00?`S1~g00@bS20fJQ1vfH!uw46!u''O1S21!s^$B6S22Q!s%7g00BUS2!{j%24O1S25O1S26O1S27O1S28O1S29O1S2:fFO5Q1~Q20fKQ1vfI!wC7HO1S2;!tP,<O1S2=O2Q!sf0LQ1vfJ!sf1!x-/!}N+2>O1S2?O1S2@!sy'A!s,%B!s{$!sj-?!~:1!s82!s%'!tk,!s$;S2C!tw+MQ1vfK!tw3!t_%DO1S2E!sZ'F!t]$g00C4S2G!v>+2EO1S2HO2O1!s{+NQ!sG%JQ!s?%!wR$3O1Q1T!sJ+OQ1vfM!sh$AO1S2I!ud&vfK!s\%!sO'PQ1vfN!wQ7]O1S2J!uN/K!sk%!tL%MQ1d!te0Q!s?&N!s?&!te7RQ1vfP!x#4^!t4/L!ty+O!sp%!sc'SQ1vfQ!xd75!wF1M!vj'DFS2NO5Q1:!#4R&vfQ!uv$g00EZS2OQ19f0O2S2PO2Q1SQ2P!t3,wO1S2QO2!}?%!#3f$>fVf1O1g00FDS2RQ1=O1S2SO3O1!#<u$i201xpB1120!tE0S!uB$Q!t61S!wg$!x|$T!t63Wf1O1Q!t%/!s|6U!x#32D!v#/U!t@4UQ2B!t83X!t8:g00FfS2VfXfUQ1{O3Q2VfYfUQ1z!s2%ZQ1vg00GhS2WfV!#9/0!}6&XO2S2YO2!w|4!s%D?!s%@i!x`/!s$KS2Z!tX&yO1S2[!u<%[fVQ1|!s2%\Q1vQ2WfWQ!u'$!sV+YO1S2\O3g00HES2]Q1vfY!x@$S2^!#:>$IbS2_g00JBS2`!y8$JnS2aQ!s3&KNS2bQ1Cf1O2S2cg00KlS2dQ1C!sE$LJS2eg00LnS2f!s;'MYS2gg00N8S2hQ2hg00NXS2ig00O8S2jQ!sQ&Q2gQ!sG$Q!sB%\S2k!sB:P@S2l!u#%PkS2mQ1CQ1TO2S2ng00QNS2og00R5S2p!sA$3O2S2qO4g00RXS2rO7S2sQ!t,9Q!t$$Q2qQ!sk$S8S2t!s7$!t4%WO2S2uQ11Q1_O1O3O4Q!sv%vO7S2wQ2RQ2hO1Q!uN9!tBBng00S[S2xg00TBS2y!tX'!tJ%!wo$zO3S2{!tE+|!syB{Q2oQ!u8&!u,%2!#@Z$2}O1O3S2~!sq&O7O8g00Te!st,iO2S30g00UGf0f2g00V9S31g00VSS32g00W3S33O2S34Q1DQ!s9%Sf0f2O2Q33O3dg00X?!we%f!vL$S35i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124!sr$!#BY&0O2S36Q1Sf0Q1aO2S37O2S38!#CR'Q1vf1!vW%39O2S3:Q1SQ3!#C^,!u}$2S3;O2O2!#3>,4f0fZfQO2i257__arith!t^$5O!#DY%g00X^S3<Q2GQ2^O1S3=!#4R$3=!#3K,!~e%g!}o$3>O1S3?O2S3@O2O2Q!}9'2HO2S3A!wk$_!|z$Q!}&&Q2cQ!|n&Q2e!xW9!z3cQ2xQ!z%2!t_%BO3S3C!z%'3D!soA3C!z%$!yf/Q30Q35!xV%!xJ%!xA%!x9,!wr4!tH%EO2S3F!vk$EQ!wb:PO2!wW1Q!wR%3AO1S3G!wR&GQ!w2%g00YjS3Hf[Q1z!s'$Q1vf[!y2&IfFfF!wEC!v{Wq!v{$!}e+3J!}eH!~V2zO2S3KO3S3L!v{+!vyAS3M!|7'ef0Q1vf0!u`&NO2S3O!v9$N!s>&!t,$P!w&&!sc$Qf0f\O!s~%5O8!#I6'!v}$IO1S3R!{C$3O1O2f[!#ID'[!#I/$3R!{D$3Hf\!w3&|Q1vf\!tQ&SfGfFQ3MQ!t6$]!t6;SO1S3T!t6;|O2Q3T!t6-|!s'$!t6%!y[%UfGfG!xC|!|#-V!|#H!xC2|O2S3WO3S3X!xCJ!x@4!u]%YO2S3Z!x@$Y!x@&!t&$[!x@,!w,?UO1S3\!w,-\!w,+\!w,&\!|O&[BS3]Q10f0O1Q10f1O1!t_$DQ10f2O1f1f0!#X&%CQ2Of3f2O2!s/%1O2O3S3^!}|%!sI,2f1!sI%2f0O2!sc&0f3O1!sA$3!sV%S3_Q3^!sB&4O1!t$$3!#[x'[`f2!tJ%f0n20010!s#$12!s-%0i262b2!vc$6i272b!#9B$7i281n!s1$8S3`Q!uR43_!v]$6!s+$7!s+$8S3af0Q19Q1F!s+$!#N71!#N44!s;5M!#CN%3b!#Cm?3cQ1JO3S3dQ1LQ3cO1S3eQ31!yi$cO!#Xh&2OQ19Q3d!ve$!s1$eO2O3dO4i291H!xc$9S3f!#\a&!u,$!t&$Q1K!s2%O2dO3Q3eO3S3gg00\DS3hQ1:Q3d!#_,$\`S3iQ1B!s%$Rg00]:S3jQ20feg00^BS3kp,2fxfcf1fdg00_CS3lO5Q!s>'0Q1LQ!#Q[5!vD2!s%'!v8CmO1S3ng00`VS3oQ!s%$f!vE$1vf`!{~&pO1g00aXS3q!#S%0!#Hk-!s2'2<!t89rO2S3sO3!t&&a!#4q%tO1Q3qQ26!#JG&!sz2!s+%!#IU5S3uO2S3v!sx+bQ2UO2!su&:f]!{k$3lO5O4!|j':Q1Ef0!#a^+2JO1S3w!y4&xO2S3yQ1Lf`!#b8$!s[62T!sS&zO2S3{Q1Lf_!sS<!vG&?Q2>O1S3|!u,%}!sh&~O2Q1LQ2CO1S40O3S41Q10Q1AO1S42!#D4'bUS43f0g00c\S44Q42!t+'N!so%45Q!s=0G!#TY$46!sE$!sB&3z!s/'x!s/'~Q2_Q42O1S47O3!s$+2g00d<S48O3S49!uK,2f1O2S4!s2$e!#44$!#R@&:1q!~1$:!#PX$O2i2;2R'!~n$;O2i2<1b!s3$<Q3`Q!~U13m!u<&;Q3n!}J'm!}J24;!}J,n!}J&!}E&4<!}E1m!}E-m!}E&nO3S4=Q!}@%4;!}F$!};,Q!}6%f!|q+dQ3dfeQ!},1f1Q!|-+e!{&+!|-$4>O1Q!{A-b!{A%4?O1Q!z^-c!z^1^!z^8!z>%a!yi1!y~%!zS+41Q42Q!wb+!wY%f!wY/!wT1!wN'!wI%g00d\S4@g00e=S4Ag00fES4BQ20fcg00gKS4Cfbg00hOS4!wK$44Q1Cfa!s-&]!s-&\!s-&_!s-&^!s-%Q2!sW&!#[E%_!vC&EO1S4F!sA&4E!sJ0`!vP&GO1S4H!sJ'GQ2_Q1CO1!z\-!s$+g00hlS4I!s0$j3S4Jg00k6S4KO4S4LO3S4Mg00l:S4NQ48g00mBS4Og00n4S4PQ!#cH9!s%X:O1S4QO1S4RO1S4SO1S4TO1S4UO1S4VO1S4WO1S4XO1S4YO1S4ZO1S4[O1S4\O1S4!}f$^O1S4_O1S4`O1S4aO1S4bO1S4cO1S4dO1S4eO1S4fO1S4gO1S4hO1S4iO1S4jg00o<S4kQ1TO1O4S4l!~E$Ag010DS4mQ4PQ!sV%nQ21Q2:Q!uz+!sh%oO1S4pO1S4qO4S4r!se%Q4mQ4nQ2=!sX,!sK%sO1S4tO4S4u!sP1B!sP-!sK$vO1S4wO4S4x!sP'!wW%11LS4yg012>S4zQ4jQ4kQ1rO1O2S4{Q!uB-|!s_,33Q4yQ!sU,t!sU%}!sU/~!t`1F!t`-vO1S50O1S51O4S52!sP,51Q1T!v0$3O1!st-53!u+/!tK$!sB%!sJ/4!t@1I!t@,!t;%5O1S56O4S57!w]+3FS58g014NS59!tw&!#`K2@!#;5,5:O3S5;Q59Q56Q1TQ1dO3S5<O2S5=!tN1K!tN-!tI$>O1S5?O4S5@!sP&58!so$?!so$!#F/%3S5AQ!sw%B!v7-?!v7:C!w\1O!v77D!tg1L!tg-!tb$EO1S5FO4S5G!sP1M!sP$kQ3uO1S5HO4S5I!u1-!u}%F!u4'4O1S5JO3S5KO2S5L!sP-AQ!s:%M!s:'DQ2_Q4A!uf%NO3S5OO3S5PO3S5QO3S5RO3S5SO3S5TO3S5UO3S5VO3S5WO3S5XO3S5YO3S5ZO3S5[O3S5\O3S5]O3S5^O3S5_O3S5`p-0Q1!#W+W!#M_9sg015T!sB7f3O6S5aO7S5b!#Wh&g0168S5c!#NSVg016\S5dQ2n!#Mg&6!#W%Bi2=4__p!#J-$=!us&1RQ36f1O2S5e!#=g$f1!#wJ%17CS5f!#:M'!#W7'!s+$=f0Q1Sf^Q1pO2f^fRO3!#N1$!#hs&Cg017`S5gQ4LQ4jO2Q!s1&!z9&2S5hO3O1eQ!#:w%!sC$lO4eQ4@!y}$MQ4rQ5_g018dS5i!sK%!#=j$1!#se$_f_fHg019nS5j!#;/$1C!u<&`f0O3i2>1z!uf$>!xXC!#RcA5dQ2q!w1&!#W5A5k!tT,0f0O3!#Vh%5lf0f`!#QQ&Q1bf_!#^z$g01:LS5mQ1dg01:iS5n!#:P$5oO2S5pO2S5qO2g01;IS5rf_Q5qg01;lS5s!#\@'f_O2S5tQ1S!sF$O2S5u!#[s$!s;'!#`6$!t5$!#=c$5vO2S5wO2S5x!t,$<WS5yQ5tQ5u!s+$xg01=@S5z!s4$tQ31p-0Q5tO2!y6$=fS5{!ub$CQ1S!ue$!uy$0!s4%!xr%>KS5|Q1Sf1f0O2O1i2?1y!sM$?!sS%S5}f_f_!#E/$f_O2Q5qQ5wg01>iS5~!t-'!s%/V!t:0!s19V!sS&!s}$g01?OS60!td+@2S61Q1V!td&4O2i2@1m!sc$@!#S+%62Q1WQ1W!#Fq%1WO2S63Q5pQ5vQ!tg85m!tgE!sJ$!tg+Q!tb'Q61Q5m!t],!tX14!wz%!tX'dO2S65Q5o!yH%@VS66g01A;S67!t\-nQ5n!tT:67!sr&5nf0O1!t>&0S68Q2:Q1dQ65O<S69OBOBS6:O<O6Q1!#f/~!#f/@!}0'S6;!#o0E!#lq,9O3S6<!#\b'S6=!#f#Qf1O2S6>!{#$!#i`&tO2S6?O2O2S6@!#f%1`fVO2S6A!#\n%4O3!#7?$iQ2a!#yq$6BQ6B!#JX&;Q6BO1S6Cg01AZS6DQ20!#U3&Q5gQ4CfcQ!#IY-bQ!#IA/!#Ia'`Q!#Ia/!#IY/3pO1S6!#IF&3p!s@-tO1S6!#Ii&3t!#IE>Q4IO3Q4JQ4KO4S6GQ4nO2S6HQ21!#~z$:O4g01BZQ6Bf0O2S6I!#^^&g01C<S6Jf0O1Q5gQ6GQ4qO2O3O2i2A2bs!wA$AO2!#8[0r!#8[0uQ5^Q!#8V0!$,=%^f^fGQ!#8Q$^!{d$D!v&$!#6{$012>Q5kQ5lf0f_!#6~-^Q5qO2Q5r!s0$Q!#6L-^O2S6K!#;%$5qO2S6L!#6L$!s;+wO2S6MO2Q5yQ6KQ6L!s+$MQ5z!s/$K!#6+%6KO2O3Q!#6#<5}f^f^!#5U%^!#5U&Q!}'`!|x9!|KS1!#Zt$!#xE'6NO7!~++!|XI!vn+!y#$O!#tl%kO2S6PO2Q!|M4_fT!#oP'!|J-!|B/6CQ!|516H!xw$!zA&Q!z5,Q!z01t!z0%!z&9u!z&1xQ5]!z&2!$3D%2CQ2CfF!z+%Q2C!z,+Q2C!z--!w{2g01D9S6Q!wA&!#?[G!#tK$CO2S6RQ5dQ6R!#?fA!tV+Q2CO3f0!{O+Q2C!{P'!s1%!{Q/!t1&SQ1S!sN'S6T!{S&!s<+!{T$U!{T&SQ6T!s+$U!{T$SQ6S!{T'S!{TD!tn%!#9u%2C!{W3!{T3!vR4!#9<[!v^+S6!#o'A6RQ2oQ!#9-,!w8=!vB-!#8a$!w='!z}PB!z}Fw!z}?x!z}1|Q5\fP!sm&!#HF%{O2Q5hO3!s_1|!s_1~Q5[fO!#I:'!sb'}!sb&!#H}2~!sd052Q5Z!|D2!$;'$Q4FQ4FfE!|D&4F!|D,6E!#7L4Q6E!#7M,Q4F!z|+!s1$!z|04FO2S6WQ1S!sN'S6X!z|&!s<+!z|$Y!z|&WQ6X!s+$Y!z|$WQ6W!z|'W!z|E!u@$!z|&4F!#7U~!~|GZO2S6Z!#AZ1[!#85R3>O1O3S6\!si+]!#88OS6!#<d$!wZ$2Z!#8;$_!#8;$3@O2S6`!#8;3S6a!xW$f6!#8?WF!|@E51O2S6b!|C<52!z|13Q5Y!z_0!tV;eQ1L!$</$!#Yi$!tR81T!tG/!{F%S6c!|,+4F!#ZP'1TQ1TfD!tJ&1T!|',1T!#9I<Q!#9DPnQ!#V+-!#99A!t`$!#9901T!#PO/5n!ut+1S6dO2S6eO2S6f!}^%1TQ6f!}^01TO2S6g!|b$TQ6fO2S6h!}^&!s<'!#QX/!#}:&S6iO2S6jO2S6k!}y&gQ6h!s+$k!}y$gQ6g!}y'g!}yE!t\$!#Mb&!te$lQ6fQ6jQ!#P}^!#P='63Q6eQ6i!#P2_!#OY'65Q6!v++Q66Q!#OIK8!yw,!sd&!ui&!vx,mO<OBOB!#<g~2x!z4-!sSD!#4F-<!#EP'!#<oA!yU11d!#pb$!#<w0S6nO8Q1v!~9$TO2g01DWS6oQ4FO1O6!#3zDb!s]$!~SB!#=A%!#]y&O3S6p!#4+:3!#4+04Q5XQ6l!#<f&h!#=B$S6q!s[04!s[17Q5W!#<_1!$O]%4EQ4EfC!#4~&E!xg$!t%$3p!#3Z,1!#^S\3CQ5d!$28+!#J&E!tM%YQ3Y!#^R&!#^O1Q4E!#>$+E!#>$3EO2S6rQ1S!sN'S6s!#3H%!s<+wO2S6t!#3,%rQ6s!s+$tQ5z!s/$r!#3,&r!#>$EEQ4E!#>$&E!#>$h!#X\C!$>wH!#Eq,!#WvL!$>b'!#F#$!#<{-Q!#WW6!#<rCI!#<rE6!#F4=57!{41=Q5V!zo1!$^I&bQ5:O2!#?>$!$76&3p!#^G%v!$,1%FO2S6w!#|='>g01E8S6xQ1WQ3?O2S6y!#3/&WO2S6z!yn&3?!$A5$1TQ3@!v6-000S6{!#:]&!sY$|g01E`S6}g01F<S6~!t&%!$6{$!$6<$B2Ha!tN$BS70Q6|Q6}!t6'!t'/!sF$1Q!tl%2XO2S72Q!ta+2X!ta+2YO2S73!td074!t#&!tO%2X!tO,!tI'5!tI0!sk%6!tL17!tL&1jO2S78!tL,1j!tL+1k!v/279!tI01j!tI5:!tI0!sh0!sF$;g01F`S7<ff!tg&=!#U{%fO2Q76!u&'Wfh!sF$!tP3>!u-'`O2S7?!u--`!u-,a!s\3@!u-1`!u-5A!u-1a!u-3B!tF'[O2S7C!tF-[!tF,\!tF3D!tF1[!tF5E!tF1\!tF3Fg01GQS7GfkQ1cO2S7H!vN&k!$?d%T!s>$!s1'bfm!s6$!tX3I!u6'mO2S7J!u6-m!u6,n!s\3K!u61m!u65L!u61n!u63MQ7Gfm!}c%7N!u1&m!t~,!s>$O!u4,o!#=Y%!tV1PQ7<fn!yG&Q!sl&n!yG2p!yG8R!#83%!#Z24HBS7S!sA$bQ1Cf2O2f!#A/'O4S7T!#7wAg01H`S7U!#APU!$F`$!$Yi$!$sw%2S7VQ3WO3!#O607W!sqH!$GS'{O2S7XO3S7YQ2xQ7V!so+Z!#O<,!u'^!t8'5:O2O3S7[!$Rs+7VQ3BO3S7\!#CyH!s[%\Q2zO3S7]!$Sd6F!t3%^!#;8Ki2C4__x!#8T$!#HH'!#9A&1!$pd$0O2S7_!s:&0!vS&`f!wK$aO!$q<,1!u]$S7bQ1vf2!$5@$7!||'vQ7c!{#&d!sS%2FO2S7e!#<O2!s+$Cf0fpfrf]!#{r&i2D8__sat40!u>%Di2E!s8'!uJ%Ei2F!s8'!s\%Fi2G!s8'!$;i$Gi2H!s8'!v4%Hi2I!s8'6!s8$Ii2J!s8'7!s8$Ji2K!s8'8!s8$Ki2L!s8'9!s8$Li2M!s8&1!#Gu$Mi2N!s8'!u&%Ni2O!s8'!u&%Oi2P!s8'!u&%Pi2Q!s8'!u&%Qi2R!s8'!u&%Ri2S!s8'!u&%SQ1vQ4E!#Nb$7fQ6oQ4EO1S7gO6!$NV+!#]9%nO2S7h!ws&i!s?,56O2S7j!sk&k!x#,j!x#&l!s4$h!x$&mO2!#@42=!#@40@Q5U!#HB1!$p4%4HQ4HfB!#@Q&HQ!#Fs'6F!#]{6F!#Fy/H!#Fy+H!#Fy3!z4$nQ1S!sN'S7o!#Fy$!s<,wO2S7p!#Fy$7nQ7o!s+$pQ5z!s/$n!#Fy%7n!#FyEHQ4H!#Fy&H!#Fy26^Q!#Z[$Ff7O!#Z[VK!#DgE?O2S7q!#Dj<@!w\1BQ5T!#Dj7Q6F!#RP,7r!~X%sQ1eQ6v!sF'!y2$t!#Di+!x11!sp$7rQ3p!yT%6vf0!sR-6yQ6{Q70Q71Q72Q74Q75Q77Q78Q79Q7:Q7;Q7=Q7>Q7?Q7@Q7AQ7BQ7CQ7DQ7EQ7FQ7HQ7IQ7JQ7KQ7LQ7MQ7NQ7PQ7QQ!#:[:Q!#::C!#80f!vW-uO3S7v!#9G1wQ7W!#9Ja!sz&!#8~H!#8p%q!#8ZK!#8R80!uO,!#8@$xQ7_!#8C0!up-yQ!#8>&7df1!#8$<!$Fh%q!#3^%zO1S7{fD!#8;&!s+$D!s+$E!s+$F!s+$G!s+$!$Vy$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$!#6'$H!{2&|Q6oQ4HO1S7}O6Q7fQ!#636!|s%~!uc-80Q!#5z&!#5o%~!sx%81!#5o4B!}91CQ5S!|G,!#cq-H!#cq1AQ6nO8Q7|Q!tl$!#39B7q!#Yr9!#YS<C!ti1DQ5RQ!#YA1DO4eS82!sL-GQ5Q!#8$1!%$$%4GQ4Gf@!uT'GQ!#8$'3t!#YDh2{Q5d!$is+!#YDKNQ3N!#YD,a!#9I/G!#9I+G!#9I3GO2S83Q1S!sN'S84!#9I$!s<,wO2S85!#9I$83Q84!s+$5Q5z!s/$3!#9I%83!#9IEGQ4G!#9I&G!#YD~!#YD,!$x@H!#YDX!$ut&!#YD4f0fafX!#;`WL!#;`EF!#YI>G!{_1IQ5P!{92!%/Q$Q3uQ3uf?!{9&3u!yj-u!#n3km!sv%O2S86Q5dQ86!#n>H!tk$!#n>03u!{3+!s1$!{30!t1%7!wX$!sN%S88!{3&!s<+!{3$9!{3&7Q88!s+$9!{3$7Q87!{3'7!{3E!tn$!$]a&uO!$$Q~!$$Q/!v^,!sS@86!$$NM!v?+!$$N]M!zuFH!zu?I!zu1LQ5O!#6k0uQ!#a/+tQ5JO2S8:Q!#`}-!#Bf~!#Bf~!#Bf=7VQ3K!#Ue28;Q!#Twc!#Ta12zO3S8<!#TaM8<!#UZ&!wP$=O3S8>Q2xQ!#TVM!#Bz81!%FJ$0O2S8?Q!#T:,!#T0&1dO2S8@!#O/'8@!tS&AQ!#S~=qfrf_!#Bi~!#Bi3G!#Ao%BQ6oQ4GO1S8C!#Ba'!#QX/FO2S8D!sU&E!uO,D!uO&FQ!#QM6L!|A1MQ5N!|A3!#LU$8:Q!#LJEt!tF%8:!#LJ~!#LJ~!s=$wQ8;!#KWg!{tJ!{[%!#KW]7xQ8?!{J,yQ!{@'8A!#K2=qQ7{fE!{5~!{51!#Hw&8BQ!{&-80Q!zl'8FQ!#J?6M!#HT2!$_~%Q82g01IDS8G!sB%O2O6!s$Ig01IeS8H!t3+!$b2%lQ5`O3O4S8IeQ8Ig01Jl!s?$!t]$dQ6G!$v#%AQ!$c9'!$ah+!$b,'!$b`'G!sS4!$d;&!$dh'!$e@+!$es&!$fz&Q!$gU'!$h&'!$hW+!$i2'!$ij'!$jT'!$k/'!$kb'l!vQ'!$Mh6!s$7S8Jf0O4Q!v@%dQ6GQ8JO4S8KeQ8Kg01L:S8LQ1!$xB&d!$yJ&IQ1JO3O2S8MQ1Lfc!${93dQ45O2S8N!${X'S8O!sH2!sr&Q!sr+PQ1Lf^!sS%QQ6}O2S8RO2f]Q8LQ8OQ8Rf\!s1$QQ6}f[Q1JO4O4!$v,-!t]$!$R%%d!$R%/cQ!$Qi/!$R1'!$tt&!$R1%!$R%/4>O1!s4&4>!s=-?!s=,?Q!$Q{K8SQ4nO2!vI1!v?$Q5gQ8SQ4j!sD4P!sD-PQ4oO1S8T!sL&6}O2O2O2S8UeQ8Ueg01LUQ8SfdQ44g01M]S8V!$Rn$N=S8WO2S8Xg01OES8YQ1CQ8WQ1IQ4nO!z>$8XQ!s=,NQ4j!s=6QQ8TO4Q2_Q8X!ui'S8ZO3S8[eQ8[Q8L!#H5'fdO2S8\Q1SfdQ1\O2S8]!#H3$!sH+`O2S8^Q1Sf`Q1pO2S8_O2S8`!sK&!$b%&3@O2S8aO2S8b!sf0bO2S8cQ1Sfb!sK&!tB$e!sK0!s^$fQ1Sfa!$Or$8gO2S8h!sK&!$Gw'!sg%iO2S8j!sg/!#ZG%b!#l;$8kO1S8lO2S8mQ1SQ8l!s_&nO2S8o!s_08!t<$p!sM$k!sM&qO2S8r!t-6!#m0%8sO1S8tO2S8u!s_$t!s_&vO2S8w!t-1sO2S8x!sM$s!sM&yO2S8z!|J&{O2S8|O2S8!s5$~O2S90O2S91O2S92O2S93O2!|`$\Q8]!$n`[!$m|+Q6;!#:rG=S94!t=&5eQ6>!#:V3=S95!$lc$e!yS$fef\!#:`'!$pXq5a!#FCA!$WP4Z!$WP-96O7S9!#?-+96!uzI!$o{'f1!$WQ%\O2S98O2S99!$a:%\!#=j5!$ot$Q1TfeO2S9:!v:/O4!x=$`Q93!s/$^Q8_Q94Q!vl'a!$pQ$afU!vl~!vlG!#gX$pO2!vd+!#Bi-9;!va[!%lC%!v[$p!v[@a!u~1!vX&bQ9!{x$5tQ8a!v:s6;Q5a!$L[-!|<L<!u`+Q6Of1O2!|C:!$v$%`Q1nO2f`fV!|C~!|CSh!|C-!u{/]!xZ[n!xZ,3@O2S9>!x]88^!v#/!xV&eQ91!s/$cQ8d!|0/cQ1aO2fcfYO3S9?!v\}vO7S9@!u}`37O2S9AQ!uo:!{N%c!uD,B!uy0hQ90!s/$fQ8gQ9<Q!yT'bQ1kO2fbfW!yT~!$f^0N!usU6P!~G+k!~G:8c!u;/!um&jQ8~Q8LQ6SQ8i!#_eC6V!#^M;6S!#bQ'31g01OeS9Cg01PKO2!t:&oQ8}!s/$mQ8n!#3Ts[!#3TZD!#3T,_!#3T=E!y[%!#@0&2HO2S9FO1S9!%Z[$Q9Gf9!y:~6]O7S9H!|2TS9I!y@0`O2S9J!|58S9Kf0Q1eQ2ZQ9G!uI2!x4&rQ8|!s/$pQ8q!u]\!#A\,3D!u>KL!t=&5eQ3F!u47MQ!#4Rc!#43,!#7y?!$J+%!#|k&!}hP9AQ!%ai%@!}b7Q!#4I1wQ8{!s/$uQ8vQ9DQ!zI1!%,%%9NO1S9O!zI&Of:!w~'Q9IQ!xF/O!sF2!t4&zQ6!}T%xQ8y!xFg2|!xFKP!xF-:!xF7Q!#71$d!#:+$df[!|ud!xUK!#u=%!xU_9!xU:!#:2'd!uJ1O4!#Tz'!s$1!#L^-g01Q1S9RQ4Cfe!#U2/d!#Tr0!#U:'b!#U:0!#U2+8l!s/'k!s/'t!s/'s!#U$L9SQ4hO2S9TO2Q1SQ9!$Gw$!#RD0Q9RQ9SQ4iO2S9U!sO&U!#F#'!sO5oO2S9V!sO&V!%jC%!sO7pO2S9W!sO&W!sO>sO2S9!$OK%9XQ!&5l,!sO2vO2S9Y!sO&Y!sx=50O2S9Z!sO&Z!sO>5O2S9!$Kx%9[!sO>>O2S9\!sO&\!sO>EO2S9]!sO&]!sO'!#X[&!s$1S9^eQ9^eg01R5!uX$4Q8V!$c[$O2S9_Q8Y!$ci%4hQ1\!#XA$!s=0iQ1pO4S9`!s@4oQ3@!sW6p!s=9sQ1k!s=6v!sT850!s=95!s=9>!s=9E!s=%2_Q9_O1S9a!{87S9bO2S9ceQ9cQ1JQ6}eQ6}eg01S>Q4Cff!|x0eQ!|`0!}$+!#_D&!}$&!|x,9G!s/'!%1n&9O!s/'N!|xLQ9aO2S9deQ9dQ8Lg01TGS9eQ20fhQ4Cfg!ts0f!t[1!t{+d!t{1!%VW2d!#@n%fO1S9g!ts'f!sJ0e!#9o%hO1S9i!sJ'h!#39MjQ8Yg01UOS9kQ32Q5;Q48O4S9lO4S9mQ1RQ!uO'!sR$Q!sM&9!%P`%!%Ms+9n!s`&oO4S9p!s`<<!sM&qO4S9r!sM<A!sM&sO4S9t!sM<K!sM&uO4S9v!tC>33O4S9wO4S9x!st>!sM%yO4S9z!us>4nQ2UQ2BO3S9{!s[&|O4S9}!#^&$9~O2S:0O2S:1O2S:2O2S:3O2S:4!#]x$!#3J$1vff!$OK$!%pX&fQ5:O2Q6?O2!#>@g!$&uD!#{;+!#<HN5e!u9&7e!#<H;fg!#^j$gf^O3S:5!#>ob7!uMI!#~^$!$+o+!#>oO9Q!#}D$!wG$!#>o<g!uM,6!#>r+!#8i&!#{d$9j!$NW$:7!xQ0Q:7!xR,O2eg01VUS:8Q9jQ5;O2eQ32p-0g01WZS:9!z2&9lO3g01X7S::!zP'g01Y;S:;!sI-S:<O4Q!ss%:<O2n!%u9&20101eQ9meQ8LQ9pQ:4!#|:%9gQ!#Zg&!to&!#3b&2HO2S:=O1S:>!$A]+!$8B'012>!{1,9g!uW+9g!sT2!#GX-:>!#GF$:>f;!#DrdH!y%Jv!y%VS:?!y+'J!y+$y!y+:S:@!#IR':>!uR2O4!v1'TO2Q6oQ9gO1O6!yC651O2S:A!$Cu$!yC+A!w@4e!xN&9n!yC+Q!y>,oO3Q!y9,Q!y4,oO3S:B!y4,B!y46p!y4%rQ:3!y4'f!y43:=Q1d!t[+S:C!xx4fO2S:D!x{'f!sU,S:EQ9LQ9Mf!#ji&aO2fe!#HG+S:F!#Jn~!#Jn$yQ!#PK%zO3S:G!y00S:H!#K#S!$7>$E!u]/I!#3A79:!ub1J!y2&f!$/d$:K!y5$fO1S:L!y896O2S:M!sU&N!y;,M!wY1O!y9'5<!y97q!y9;qO3S:P!y9,P!y96r!y9%tQ:2!y9'i!#3G8!xg%S:QO1S:R!#3GDi!#3G+i!#3G>R!#3G%Rf<!#Sg':?Q!};/R!sF2!w/&i!};,i!};;!x-$S!};2S!};<5A!w$7s!w$;sO3S:T!w$,T!w$6t!w$%vQ:1!w$'h!};4QQ5J!x`-U!vl4hO2S:V!vo'h!sU,S:WQ9PQ!#U$&f!};%f!$eo+S:X!};~!};/2{Q8=O3S:Y!};2Z!};Z9!u]/[!#=V=f!ui3\!y9&h!|k&]!y<$hO1S:^!y?9FO2S:_!sU&`!yB,_!w`1a!y@+K!y@7u!y@;uO3S:b!y@,b!y@6v!y@%xQ:0!#7U2:!s+$7OQ!&&F%1YXS:cQ20fiQ1Lf0O1g01ZXS:dg01[8S:eQ1d!$Vh%S:fO4Q33O3!}^2RQ:DQ:E!#Rg$!t&'Q!s}%hQ1LQ9fO!$G0%33O3S:gO2!y^Y!%+ZG:H!%+0Q:IO!$Qb2ef[O!sW%5Q8LQ7OQ:gQ!#kKB!#G|E2z!$<1&!#ku:7O!#ku&g01[US:h!xt&fQ2:Q:FQ:JQ5sg01\dS:i!$\3'2:!z%&!%:5%!#6b$jQ5{!#Sn%:iQ5nQ1eg01]>S:k!%:g36m!%c,,!uba7u!ubI:j!ub'S:lO4S:mQ!&Z5':=!&Yj0Q:=Q5o!#Y#$fEf1g01]`S:n!}:'vff!#Ep%o!&/Z$f1O2S:pO2S:qQ1SQ:p!sl$o!sl$S:rO2S:!%5A%!sG2!$|Y$O2S:tQ5yQ:qQ:s!sJ4!$R],dO1S:uO2S:vO2Q5|Q:qO1!$S3@:pQ:p!$S3%!tr%wQ:rQ:!%i{91vQ!%AeDv!sS&!%i{41v!%i{9:xQ:oQ:o!tX'oO2Q5oQ:uQ69!%@Q$f0O4Q:t!sr&!y+3!$EkD!$U-V3C!$jq0:y!z,BVQ2oQ:G!#}K4!tL:!swI!$|c2QO2!#~W,!#:%G!x-+!zb$3Yf1O!#x[&vQ3!&^9%:zO!#a{&eQ3Ef!#~l%2!$O`$!&di&!#:T3Cf0!{O&3O2S:{fh!%,]$2125i2T3Hx!|j%TO2i2U2Hx!t`$!#>P$0O8O4O4Q:KQ!#E&&:O!#7d::NO1Q!#8J/e!#::-5<O4!#:_4w!#:_:wO3S:|!#:_+|!#:_5x!#:_$zQ9~!#@y2:U!#<c+5JO2S:}!u$0!#:e&Q:dQ:eQ5J!#:['~!#:[;VQ:W!~g&}!#:[5!y_$6!#:[&;0!#:[|2|Q:Z!$eGQ:[!#:[3ff]!#:[-:}Q;0!#:[f8=!#7wC}!$#R'!#:V'hQ26Q:XQ:\Q5sQ!#:Q-6!#:Q0!x=$;1!#:Q4Q!#:L96Q5J!%vq&!sb$2!#:Wh!u^E;1!#:W';3O4!#:T,Q!#:T2QQ5nQ26O1S;4!#:\%Df1Q!#:W-g!~f%;5!#8Y$;6!#9`+;5Q;4O2S;7O2S;!$f=%!sG25J!#:M%;9Q5yQ;6Q;8!sJ3!%Rg-JO1S;:O2S;;!#:M$;6!#:MH:wQ;7Q;;!#:B_:x!uK$5!x#&;5O2Q;4Q;:!%T6R!xl$;2O<!#:G,;9Q!#:G~!#:G22{!#:G0;<!#:GGY!#:GK!swI!#:G2T!#:GcN!#:G0N!|n&=!#:G-9!#:G2T!#:G=:{fi!#:=+!s+$T!#7,%!#:01]Q!#Mp&:a!#79::`O1Q!#7w/!#:00K!#:06y!#:0:yO3S;>!#:0';>!#:05z!#:0$}!$&i%!#O^,ffQ2UO2S;?O!#ks+2B!#OQ'!sR&!#m,$2S;@!uE5;?O!#M5-;A!#9X[!{&:sQ96!z'E!#L,F!z$2!uo$BO3S;!&bk';D!#U9G!si+!v3$EO3S;F!#ec0!#;MG1RQ36Q98!w-+1!&l5&!ti$GO2S;!%IP$!s;$!t;$I!#\X'!#;|/gf^!#;|-;@Q;A!#9D`;BQ2xQ;E!#9DC@!#;|3;?Q2:!#rHf;D!#qvR;H!$4g5!#q\~!#q\/!y5%;!#e]%;J!#qjb1vQ;G!#d5+!uQ7!#q`%Q!#Q4-1vfg!yZ&K!#=h1;K!#Q>+C!#=`1h!sZ&L!#=`%M!#<s,L!#Q/$;NO2S;O!#=`%!sG1!#Q/';PQ5yQ;MQ;O!sJ3:uO2S;Q!#=P%M!#=PLNQ;Q!#=PcLQ;L!#=P&L!#P;8;PQ!#<r~!#<r2;!#P;1;R!#;yF;J!#<rL!swIF!#<_^!&p\$!yQ$S!#<i/;!'4_$S;T!#9B,;G!#<i+;I!#<b>j!#<bG1!$4,,!#z#$!tY%UO!#z:,!#:q1!#:f7U!#N6'2B!&`E%!#=::9{!#=:6|!#=::|O3S;V!#=:+V!#=:5}e!$<M5g01^G!sw+!$5o$!sz$O2S;WQ9lQ44Q;WQ9o!s/'q!s/'s!s/'u!s/'w!s/'y!s/'|Q2_Q;W!$/z4S;XO4S;YeQ;YQ4@Q8V!s%$WQ1CO2S;ZQ67O2S;[Q;[Q8VQ!s7$p-0f0!sM+p-0f1g01_PS;\foQ8YQ1:Q67Q!&?o-m!$2q/!$>-%fh!s-&!$2=%fj!s-&!$2%&!$2q1j!#^w$;]!$l_';]!sG0k!zC&^!sG,^Q!$2kJf1!%$I$O1f!&IK%V1si2W1kn200112?00012112V12Wi2X1a!s?&X!s?'?128!zp$XS;_Q8Y!vM%Q8Y!vH%Q4nQ21O4Q2:O4S;`!wc$[!sN:=!sN+a!sN@B!sN+b!sN@F!sN+c!sN<51Q1TO4!%BI+S;d!s{@I!s{+e!s{=6!s{&!sN$f!sv@K!sN+g!sv=?!ts4h!s{@L!s{+i!sN@M!sN+j!tK=F!tK&6O4S;k!sN&!t|+!tXBU!t0+l!}F$[O1S;mO3S;nO3S;oO3S;pO3S;qO3S;rO3S;sO3S;tO3S;uO3S;vO3S;wO3S;xO3S;yO3S;zO3S;{g01`US;|fjfgQ1{!#>X%!&X;$Q5ofA!#W$&oO2S;}Q:!#@U$!#AW=!#HLVq!#HL6!%{T$;!'4_&!#B7G~Q2z!%5T$7!#Q=,!#H6F!''},1O2S<0!#8l'<!'1R$Q7`!#:&%!#Gw$h!''x':Q;\fjQ!#4p7h!#4p/!#4`&!$BH1!$Bp'!$@k%!#4p+:!$zP&:=!s/'R!s/'Q!#4RKS<1!$6S$<2!&MQ-O2S<3eQ!s&'4@!zJ$_Q;aQ;zQ!y&3=!y&-!xw~!xw6=!xw$<4!xwN<4!xwg=O2S<5!xw,5!xwX<2!&JK-O2S<6eQ!s&'!w;,bQ;y!w;4B!w;~!w;1!#Ch'!|vHF!v}gBO2S<7!v},7!v}\B!v}08eQ!s&'!v},cQ;x!v}4F!v}~!v}1!$D^'!v}G7^!v}gFO2S<9!v},9!v}\F!v}0:eQ!s&'!v},dQ;w!#o3%:>!y9$\fk!sr/f0O!%Z',!#nb&S<;!s\&1vQ2WQ:=!'Rr+S<<Q<;!wz$!sD%fe!'S7,2\Q<<!#jV'6df=!#xh&dO2S<=!#jHf7uO!#X&A!#lN,!%aV+!#jZ&<>g01a`S<?!u0'!&LS'2YQ1TO3S<@O1S<A!s<%ffQ1vQ5mQ2YQ2W!&$y&<BO2Q1b!s5&O!'<G,1bAS<C!s?&Q73!#LU,bfg!sd&D!#U3$<D!%{-/g01bhS<E!sM&Q1S!ta&2S<F!sn$!s7%b!&&/%S<G!y_%<!%Ez$!sn-cOS<H!sM&Q<@!uW'Wfi!t%&T!u$-d5S<I!s@'!sS+1bfj!s9$fj!sR'Q2W!s:&S<J!sJ&k!s6&KQ1CQ<?Q1vfl!#IR$<L!sx&!vh&Q1vfm!sA&M!vs/Q<M!u~&Q1b!s3,!tD+<C!s;'!vn2Q1vfn!sx&N!tV&O!vy&O!vy0Q<EQ!sI&Q!vj1Q1vfo!sj&P!sj&Q!vu&Q!vu0Q<HQ!sI&!vq/Q1vfp!sg&R!v|3Q<IQ!s<'!vx-Q1vfq!sZ&S!sD&S!w+-Q!s<'!sT+r!sT&T!s>+<?ft!w#1fu!zi0u!vs,!s2&S<U!vu0!s=&!zd3v!sS&!$dX%<V!vi3!sH&!vh2fw!s^&W!v]&W!v]3!sH&!zO0x!s[&X!vT1!s>&!zM0y!sQ&Yfy!zP/y!vI-fz!v>/z!#PR$<Z!~B,!$8h$3S<[O1!vT&{!vT&1dQ2Wf{!#^P%Q1b!s2+!t<'S<\Q<C!s=&S<]Q!&0;%!s4$^!vb0|!s<&_!vb&_!sq&!so'`Q<E!sK+a!so$!$:R$!vp&1dQ1bf}!sG&b!vp&b!vp0S<cQ<H!sK+dQ<[!vv,~!#9O$!vs,S<eQ<I!s>&S<f!sT,1bp+01@!s?$!s0$!sY,gQ2W!sC,S<h!sV,A!s9&i!w3%p+01C!&4F$<j!w6-c!w6&k!w6'p+01D!w9'c!t-&D!&4X%!t&&!s5'!tW,lQ<C!s@,S<m!wB'!s4$n!wB/p+01E!s?&o!wE&o!&5`/S<pQ<E!sN/q!su$c!wH0c!sr&F!sJ&r!wK&r!wK2sQ<H!sN/tQ<k!wN+p+01GQ!'}I'!sZ'uQ<I!sA,S<v!sZ,!tC%H!s?$!s0$!s\,w!sw&!sC%S<x!sV,I!s9&yQ1Cf5Q31Q9Cg01d[S<z!vF'O2Q<neO1S<{Q!$HP%Sf0!sA&S<|!#=D$9CQ!sY&!{n%<^!sY$}!w%+f8!vs$f8!sH&S<~fE!s`0!#3~%73eS=0O1S=1!sc,@!sc%@!sK&S=2fMQ!sL%!#44+fH!sL%H!sL+4fU!sL&5!sL,!%,}%P!sL+6!%X'/!%XC/!%X7-!%W}-!%X=-!%X',1C!s%?44Q2`g01e<S=7g01ehS=8!%IG$fQS=9!s1%g:!s-&[!%w=&=:g01h9S=;!sl$UO2S=<O3S==Q!sf$Q!s?%2:O2S=>!s:19O2Q!t$$Q=:!s:'!#C@%2S=?O3S=@!#Pu$g01hbS=AQ!tb'iNS=B!s1%j!$$|$dO2S=!t%+3O2O3S=D!t?04VO2S=E!s:'<!s/'!tQ14SO2S=FO3!t{14O2Q!tA$Q=CQ=?O3O3S=G!#Rf&g01j`S=H!w{%I!vm%Q=7!sj'!v++F!t`1RO2S=JQ!u^'Q!uY'Q!u1,!t~+J!t~4>O3Q!tR,Q!tM'K!tM'!s/+I!s/4!sJ~!sJ~!sJ~!sJ~!sJ~!sJh!#L1%O3!s$~!s$FS=L!#u<+SQ1C!s+6!&FL$9O2f:!&FL,=Mf4!s5,f2!sM&5O2O4f!ss1!sL&f:!sJ&7O2S=NO4f3!t66:!t63Of6!sA&8O2S=P!%,O%!#w7B!$#F9!'@nVz!&ic/O6!#~NIp!s+$>O2S=Q!sh$y!#6;$kLS=R!t#&!&I%%PO2O3!s3'XO2S=S!$4v+8!t>,!$7gm!$/<$!t@%6O2S=T!#WlG=T!%Im3!+'3&O3S=U!#Wy'S=V!u-D!wjm=U!wj2S=W!$'=N=QQ3BO3!wm+Q!wh%=UQ7VO3Q=TO3S=X!wX~!wX2gO2S=Y!wXIYQ2oQ!w@0Z!w@Z!vRK!{6-!vG,2qO3Q=YO3S=[!vGL!&RKb3|O2S=\Q7uO3S=]Q2xQ=Q!#_uM=QQ3WO3S=^!sa$\!vc-_!u2w!tq%!xS&4O2S=`!t|O`Q3KO3S=a!t|4b!t|x^!t|-?!#EU'c!u%OcQ7XO3S=d!wb0O7S=e!u%}!vtJ!vf&!tc/f!tcx!t6%!vVI!vH&`!tc-g!~-D!sw@S!&}C0!$2TA!}2GqQ6ZO3S=hQ!&+g-!s:%i!t6&S=j!y7Hi!}s&k!sr,=h!#r~&\!$IG1!s$7!$3zFi2Y4__x!s:%Yi2Z4__x!sB%Zi2[4__x5!s4$[i2\4__x6!s4$\i2]4__x7!s4$]i2^4__x!$'X$^i2_4__x9!s4$_i2`5__x1!$9,$`Q!#Oa@<[Q!'Ws&!#\-%5!#\-'f:O2f6!#_I,1RQ!+R3&!#QY&lQ<@!sh+S=m!#dJ+7Q2HO2!#`Q'f4O2f;O2S=n!sv0!+Sr%!sv'oQ!sj'f9!sb,5O2f<O2S=p!sb,!&0h&;!&I^,=qf!#nK'f9!&^Q$;!#Z#$!sU'<!#jc,!sR0z!t2%O2S=r!t+0|!sP3{O2S=s!t#6|O2S=t!+T|$!sd'zO2S=u!t$%!sS0z!tj%!sP,{!tO,v!uy&?Q!+X#'!sL&2ZO2S=w!sj%!s3%xO2S=y!sH%Q=x!v,/z!s9$w!z}%!$:C-!s+_!$;#'!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$!+%z$`f0fJfWf^!$5%$p+01!+2,$O1S={fIp+01[!s<$p+01]fXf_fOf>f]f=fdfnfop+01Hp+01!sQ$Jp+01PO!&,1$!}+%!&,Cei2a2H!#pk$ai2b2H!t$%bi2c3H!&a?%ci2d3H1!&bN$di2e3H2!$=y$ei2f2r!s2%fi2g2q!s2%gi2h3H2!$Fe$hi2i3H!u%&ii2j3H2!&at$j!sk'k3H!#3C%ki2l2r!s2%li2m2q!s2%mi2n3H!#3n%ni2o3H2!u,%oi2p3H1!&d&$p!tr'q3H!&b]%qi2r2r!s_%ri2s2q!s2%si2t3H!&c<%ti2u3H!&c[%ui2v3H!&cz%v!s+$ci2w3H!&dY%wi2x2r!tL%xi2y2q!s2%yi2z2H!tW%zi2{2H!vQ%{i2|2H!t\%|!s+$bi2}2H!t<%}i2~1r!s1$~!s+$:i302H!tL$30i312H!uy$31i322H!tQ$3!v3%a!s+$9O:Q:>g01koS=|Q:=!%,#$vQ:>Q!%,<&:>!s;$!$/z9<1Q51!#ci$!&TM/O2S=}eQ!s&'!#z8+eQ;v!#~73I!$-K~!$-K?I!#^?$!$4DN=!$4DgIO2S>!$4D+>!$4DX<2!'&c-O2S>1eQ!s&'!w;,fQ;u!#~M&=Q!#~M;:!#~H+!wi%eQ1|Q:=!wb&>!wb_!+=MB!%9z$!+=4R3ZQ1eQ:zQ!+<n1f!vV-!%=E%!{5'=!{5C6!{5-!vs&2eQ!s&'!vs,gQ;t!{04K!{0~!{0AK!{0$>3!{0N>3!{0gKO2S>4!{0,4!{0\K!w;05eQ!s&&S>6!w>-hQ;s!{3'RQ!$-02Q!#xU$2ZO2S>7!$-0-<B!$-%%[Q>7!$-%-?Q<=Q<>Q<?!$'C&!#|F'gQ!#|F-g!#oF&<D!#|<0!$'=%!#|<-!$'$$SQ<G!s[&!sT'E!$&{'!#|20!$&d$S>8!vh%>8!#|23!$'-2<J!#|$1j!sG3Kfk!#{v-k!#{i'1bfl!s3+!$'B$!'&~%>9!uy1Q1vfn!sA&:!v+/Q>!#Ea&Q1b!s3,!v5-!s;'!$'B5!%-5$S>;!uk&<!vK%><!vK3Q!sI&!$'B5!'7d%>!$3j$S>>!vW&>!vW3Q!sI&!$'B/7!#~n&!$'8/!s<'!$'81r!t9&?!sD%>?!vt-Q!s<'!sT+s!sT&@!w$-fs!vu1ft!yp0t!vi,!s2+!yw/t!vg5<!%i-%<U!vR3!$'c&!vQ/!$'Y$eQ<V!ym4v!v;4!$'4&!yt1!$'I21b!$'1%fx!sM,X!ue$Y!s+$ZQ<\Q<]Q<`Q<aQ<cQ<dQ<eQ<fQ<gQ!$#7$!$#&%jQ<lQ<mQ<pQ<qQ<sQ<tQ<uQ<vQ<wQ!#{3$<y!s+${Q<|Q<}Q<~Q=1Q=2Q=3Q=4Q=5Q!#xQ~!#xQ/!#kE?=Mf4Q=O!#j|,6!#j|=5Q!#jr/!#k;+!#jQ~!#jQ:!&7d$cO2S>A!#j\W=`!#bA2>A!'4O,MO1!#jQ-@O2S>B!#jQM!#hk[!#g}Q`!#;[$5dQ!#gdM!#f>~!#f>$!v{$!#e}M!#d;D!#b_D!#`~D!#_cD!#^Ha>B!#^HO!#]WB!#]I8[!#]Ii!#]A$!#]9$!#]1$!#]%$!#\y$!#\q$!#\i$!#\`Hk!#\`24!#9+%1cf:O2f5!#8t,=lQ!#\B-6!#Bd$!#\1,!#[w-8Q!#[f3=qf!%G|&vf:!#[W-!#[''=t!#Z|&=s!#ZE2=!sX+!sF$uf!%&]$!#Z>'>!#Z>'!#Yw$!#Yg+[O!#Yg~!#YgLCfWf^Q={p+01[fB!#YU1H!#YUAR!#YUr!s+$!#TU$b!s+$c!s+$d!s+$e!s+$!+r2$g!s+$!+p=$i!s+$j!sJ-k!s+$l!s+$m!s+$n!s+$o!s+$p!sz-q!s+$!#VM$s!s+$!+rq$u!s+$!#Ws%!s+$w!s+$x!s+$y!s+$z!s+${!s+$!#WN%!s+$}!s+$!#WC%pB2130!s+$!#W19RQ=|Q:Q!#W+'R!#Nu+R!#NuB?O!#W+7>CeQ!s&&S>D!#Je,iQ;r!#N}3L!#N}~!#N}?L!#N}$E!#N}NE!#N}fLO2S>F!~X'Q>F!#N}[L!#N}/GeQ!s&'!w;,jQ;q!w;4M!w;~!w;AM!w;%H!w;OH!w;gMO2S>I!w;,I!w;\M!w;0JeQ!s&'!w;,kQ;p!#S7&QQ!#[D;6!#[D2fQ1zQ:QQ26Q;4f@!%&$&4O2Q;3!wjY!+w8B!%d3$!+vwK!vw&3OQ1eQ;=Q!+vV-f0fg!#[L1Q!#3U+Q!#3UBF!#3U,!v8$S>KeQ!s&'!#[L/oQ!#WF2nQ!#3q/lQ;m!{\-;K!$g'~!$g'-C!{?H!%3~$!{4X;S!{&%;T!zzWU!zz0LeQ!s&'8G!vY%!&rtBg01mKS>MfjQ<1Q!$v|%`Q;{O3S>NO3S>OeQ>OQ3!vw$;[O1S>PQ>NO2Q1DQ>Pg01nQS>QQ20g01oXS>RQ5>Q33Q44Q32Q48!s/3!sA5!s8+33Q2_Q32!$=x0S>SQ44Q1;Q8WO1g020oS>TQ4q!%$+%!s>%Q>TQ4t!s95w!s9451!sL5!'s4%1S>U!sT36!sg5?!s92!sZ4F!sZ5H!sZ42_!s4'!$@`:S>Vg0224S>WQ3cQ8ZQ9bg023@S>XQ!$vB'!%++&!&7o1!&8?'!$vJ%!%+4/:o!%'a':o!s=,;5!%'x+5!$vL>O2Q;XO5O7Q!y;%YdQ>Yg023`p,2fxQ20Q!xw%>SQ>V!u0%Q;X!%,p2!$x62!$x^'f!u&6!#;1$HO2S>Z!tu+>Z!sG0h!#\#%[!sG,[!u>?S>\Q4I!$xe$Q3cQ3efkQ3lg024kQ4kQ3mO1S>]Q44Q8WQ4P!#cx$!s4,!#A]%!s9/4!s405!s406!s407!s408!s409!s40:!s4,n!s/'!+a=&!s4$5H!s='t!s],4U!sk/4V!s40W!s40X!s40Y!s40Z!s4+8T!s=-\!sK0]!s4,q!s=-_!sK0`!s40a!s4,w!s=-c!sK0d!s40e!s40f!s40gO1Q2_!|^%3!s$aS>^Q44g0264S>_g027:S>`!&<\&:!&x=$44Q>_Q>`!+dO%26Q5H!s=06!s=$!+e6$rO1O4Q2_Q>_!tm'S>aQ22Q5E!u<%!&HD2!,HGR!s%~!s%4oO1!s$~!s$+S>b!vU$!v<%!&K27!vE%>bO1S>cO1S>d!&KB7!s=8s!w'0>c!tC'e!tC-!&KY-!sk750!s=95!s=9>!s=9E!s=823!uU'e!tg%f!sJ6!#q:%!sB84!s=95!s=96!s=97!s=98!s=99!s=9:!s=84Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=%!&T'8!s$c!t<$kQ5;!s/&9n!s8'<!s/'A!s/'K!sA4!s8'9{Q2_Q9k!#7V+g!t11!%J8$9kO2S>hQ!&NU$!t&%5K!ui%!s=0;!s=9AQ5<!sT9<!#9$%h!#:o+Q>g!tH&;[Q8WO2S>iQ8Y!s4%Q;j!#9y+!s=/iQ5F!s=6h!+y9+!sB4gQ5?!s=6eQ56!s=6d!sp>cQ5!s=7bQ4w!s=6aQ4t!s=6`Q4q!v+&i!#=u99S>jQ8JflQ31Q8Vg028@S>kQ2a!'=R$2S>lQ8YQ!s9,Q!sW$O4S>!,4w%>lg029I!#F;+33!#F>%!#HN,Q!#HI$>\!#G%%S>nQ!'>^&8Q>mO3dQ34Q31Q1:Q3eO2f6f5f4f3f2Q5jQ>PQ>N!s+$MfmQ4Cfk!%@^/!#GF&!#I21!%N`2!#G>2h!#G>%!#IL+>o!sG0i!#G>%p!sG,pQ!%@|K>qf0O3i331lpB0133f1Q>Q!vF7nO7f0O6ON!,7a-g02:JS>rQ>qg02;OQ>jO1S>s!,Gc$RQ!,<5&Q!,<0$2<Sg02=[Q8Zg02>cO2Q>sO2O2Q48O3S>tQ1!,6P,m!,6P3~!tA%?fS>uQ20flQ>qQ>jO4!,99%m!,8}'kQ3eflQ!,C@45g!tz%@j!tz&vO2O1g02AlS>wQ>qflg02C3!sD&x!,8q'!#kO$i341R!vH$4O2!,:c/>rQ4Cfl!xb0k!xJ1!xj+i!xj1!xb3i!xb&y!xA,y!sG0!'|K%>z!sG,z!xbN{Q!wh0!w=2n!w=8Q!w8%mQ>{!w8/n!v|+lQ3efm!w8:{Q!w-%Q>wQ>{fmQ!vw4!vr%!,>U5o!st+mQ3dfn!t034;!,>V+nQ1LQ;]!,>L,;^!,>B0l!,>B0!+QE$!,>B8jO!,>B5iO!,>B>o!,>BDf0!yF0n!yF0m!y69!y^+j!yF9k!yF&|!x},|!sG0l!yF&}!sG,}!yFN~!yF@p!yF?oQ>~!yF/p!x$+nQ3efo!yF:~!yF/~fo!yF5!va,o!va0n!vI1!vi+l!vi1!va0<L!v6+<L!s=,>9!vM,9!vMM?0Q>sf1!vM51E!,V<$Q1Efq!vS?pQ?0!vS/q!v?+oQ3efp!vS11!vS&?0!vS-?0fp!vS3!|k6s!sl+qQ3dfr!|k?rQ1LQ<N!|k->;!|k1p!|k1k!|k>n!|k7m!|k@s!|kH!y&%q!y&0p!xr9!yB+m!y&7N!y&,N!y&-;!y&,;!y&LQ>sf3!y#86!y#'t!y#?sQ4Cfr!uJ0q!u21!uR+o!uR1!uJ1P!uJ,P!uJ-=!uJ,=!{NN1!zb/t!yL+rQ3efs!y`14!zb'1!zb/1fs!zb4!vA57!vA'u!vA?tQ4Cfs!vA0r!v%1!vI+p!vI1!vA1R!vA,!%\+&7{!s/'!#<SM?2!v</u!v$+sQ3eft!v<15!v<'2!v</2ft!v<1!}v6w!sj+uQ3dfv!}v?v!}v$T!}v/@!}v1t!}v1o!}v>r!}v7q!}v@wf1O2S?3!}yD!xn29!xn$!s^2!xh-wQ4Cfv!xh0u!s-&q!x`2s!y01!#<62s!#<6$?4!xr+?4!sG0t!#<6$?!#jj+?5!y%N6!y%/x!wm+vQ3efw!x%18!y%'6!y%/6fw!y%2!u|+xQ4Cfw!u|0v!ud1!v++t!v+1!u|3t!u|&7!u[,7!sG0u!u|&8!sG,8!u|N9!u|/y!uh+wQ3efx!u|19!u|'9!u|/9fx!u|/!{}6{!sh+yQ3dfz!{}?z!{c&v!um&:!,\:0w!uc&!#;11x!|91s!|9>v!|97u!|9@{!#;1H!xg$zQ4Cfy!xg0x!xW9!y#+u!xg6?:!x<,:!s=-!#;6+?!#;6N!xP,|!w>+zQ3ef{!wR1<Q!'hM'z!u:0y!tz1!uB+w!uB1!z{3w!x4&<!u,,<!sG0x!x>&!#;:+?!#;:N>!zG/>f{!zG1!ug$}!uS+{Q3ef|!sD$S??!s=+=Q3n!z>,|!yh%!yk&!u3$@!$&;&!zF,Q1vfy!u1&A!sE+!zN,z!zN1u!zN-S?B!&12'!tp'!t\0!wH+{!wH0z!w01!wP+x!wP1!y\1@!vu,@!s=-A!s=,A!w4NCQ>]!w4+Cf|Q>a!w43~!u?+|Q3ef}!w4&D!s=+>!w40}!vm/!w4%!+Qx%?F!w74!%WO$!w4&S?G!w7/{!w7&S?H!w:&vO2S?I!tn+!}s%ef0O1Q?BQ3h!ut$!,$H$jQ20p+01@!tt+}Q3ef~!u3&J!s=+?!u30~!$3U&!tu1!%XG%?K!u?&L!y11|!tx+M!tx&wO2S?N!tx-012>f0Q?EQ6oQ?E!+vq$!v}&!viA?E!t]'!v='?HQ!u|-!un'L!un0A!sy+~Q3e!v$&!~u/@!t8/!sF%!w=+H!|%/!v,%!uc,}!{n1x!{n-!u],K!u]$K!u],!t0%!w>@!|s&!tK0!sj$!ul&MQ!vp-Q3fQ3gQ5jQ1:Q3e!s+$!t6'C!t3'!v#$f!s:$B!ut1B!ut3B!uT,!tO11v!%\$%!u|0!uE%!v#0z!v#3<f1Q3df0!uy/B!ti/@Q3d!wr&!tj/A!tj3A!y},!tj4}!tj5f~!tg1y!#<$-4<Q4=!vU'n!vU0E!tj/C!tj&D!|?&O!tm+Df0!tl0D!v00!~N$P!tr0p!%^r+?Q!vd4B!t{1|O2O3S?R!vg34;!vg1D!t{/B!t{&C!vg1C!#?l-!sF%!v?+!vg3p!%`z'!tp4A!tp1{!vm-g02D6!#AQ1p+01F!tl/D!tl&E!tl10!tl3E!tA0!to7B!to9C!to1}!#A`<!t&$!#Ac5!ut$!#Af>!uK$!#AiBfDQ8L!yf/!yL/Q4;Q!xE+!tM,1EfDQ3xO2!tT/S?S!sH3z!sH$f~!sE%T!sE3~O2Q40O3S?U!u301EfF!#R;%!ta$!u95S?VO2S?WO2S?XO2f0Q8LQ?SQ?Xg02DPS?Y!t4+!++K$3w!-dZ+3w!-eE$?ZQ42eS?[O2S?\Q!#>,&!wc%!#>0,!x3%!#=s$}!s-&|!sA,!#=f%f~!#>66!#VX+?!#VX,!|`$!s=&!&0QM?]g02DnS?^Q>^Q?!$Wj$1!wJ,f@Q?[O!,5G$:!wa-2S?_O6!v{&!u`$!yQ,!#3[$!y{+!s3$DQ1:f0!s;&BO!+v9$12<!t#0AO!#V}%E!xx$f0O6i351QpB2135!wV$TQ?WQ!wQ42T!wQ,2T!wQ&`!wQ%aO2S?b!wQ&?]Q!u`&a!u`+f~!u]%a!u]-!yv$2!uW,b!z2+!uT0@!uT7A!uT-?_!uE&!+CP$6!u@-UQ?V!u@53}!yk-}!u@&c!u@%dO2S?e!u@4!%qW$1Q40f@Q?d!u<+40O2S?f!u;,e!|$$!u7&40!u0/40!u%,f!u%&~!u%/f<!&Hl+i363Hms!s?$!%1I$9!s2936i374__rc!s4$7pB0!s:$84Hinv!s4$8!&{&$n211100001012!s/$0!#Gn$9i393Hfr!sS$9!sSE:2H!#s:$:!sRC!#4Y%!sL&0!sL-!-=X$i3;1e!u-$;i3<5Hacc!ui%<i3=4Hac!uK%=i3>4Hsok!s4$>i3?3Hfb!s3$?i3@3Hv!s3%@i3A5Hpin!sk%Ai3B4Hsc!$\5$Bi3C3Hs!sx%CQ3n!w?'29Q3e!s3/!#T-3c!#6X'aQ1Lg02F2O1fb!#9Y2!sA$GHO!-1P,b!#;K%^!#?45_!#9W'qQ26Q2NO2!sB+`!#9\0[!#9\71Ef0Q?Z!#7S$^!#9`0!sB%`!sB%]!sB7c!#7l%!#zs0Q4!-7a$O!s/'!|@$46!|@,46!-4t$!sF%?`!s/'Z!s/'cQ!-7f0Q48O3!#:~-fc!#UfDei3D2AZ!ws$Di3E3A8!s3%Ei3F2A8!s2$Fi3G2R!s>%Gi3H2R!s>%Hi3I4Rzsh!zd$Ii3J2Rz!s2$Ji3K3R!s?&Ki3L2Rs!s2$Li3M2Rf!s2$Mi3N4W39!#wk$Ni3O2W8!s2$Oi3P2WZ!s2$Pi3Q4C27!sL%Qi3R4C36!sN%Ri3S3Sh!s3%Si3T4C36!{z$3Ti3U4C2!|0%3Ui3V3Sh!sx%Vi3W4C1!tF&Wi3X4C4!sO&Xi3Y4C296!s4$Yi3Z4C264!s4$Zi3[3AmF!s3$[i3\3Am!sx%\i3]3AmS!s3$]i3^3DZ!sM%^i3_3DZ!s@%_i3`2D!s2%`i3a3H!t$&ai3b3H3!t_%bi3c3Hop!s3$ci3d2H!$&C$di3e3HPW!s3$ei3f3HZa!s3$fi3g2H!tZ%gi3h3HS!s?%hi3i2H!t@%ii3j3HFA!s3$ji3k3H19!s3$ki3l3H!%MI$3li3m2H!s?%mi3n4left!s4$ni3o2!tf&oi3p2!tY&pi3q2ZP!s2$qi3r1!t>%ri3s2!t=&!xk%4i3t1M!s1$ti3u3RNG!s3$uo").
Qed.
End FXG.
