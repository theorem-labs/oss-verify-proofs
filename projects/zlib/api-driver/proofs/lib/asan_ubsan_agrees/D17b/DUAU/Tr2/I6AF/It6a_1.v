(* inflate_table, the length count: one symbol's count incremented per trip, and the loop over the symbols; the two count walks run open, one obligation per sentence. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import ItFpA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees ItableModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import ItMemA.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_It6a_1 () := KReplay.lz_vm "#$SnC<9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr24I6AF5ItFpA4fi_SC9!s}[LibA5ExecF3rngK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3!vJu5fi_SsC56Stdlib6ZArith6BinInt1Z3add!sC=div!sC=pow!xIyF!u|yFs!s~ys1!u}yI!wA=sub!uByIsI!{u?0I45stdpp9bitvector;definitions2bv00!|^>N02!t,,4Init9Datatypes6option00C:!uOZ8ZlibSpec6zmodel6ZIface3arr!tD<4list00!sF=prod!sF>3nat00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapC=!w~m6It6a_13FXG3KC!y%p6ItMemA5ITMEM!uu25Logic3and00!zb<2le!#6X?1!s`>tC>!vCx4Walk3CLk!uG82eq00C8!z<[PropExec4getrK!|6D!#8^,!tR-4True01C!se@4BvWf!#;E[2E1:SymEx2Expr2zw!#3m<mul!yjv8ITM_lens!u9_6MemRel5cell!#7~j3D6A6Segs6a8s6a_segsK!~X@2!sEA1!#4zr7arr_get!w\v6ITM_shC;!t$h7ShadowA4shz0!||:x00I!#CJe7mstepsF!}rhmkst!ydu7s6a_rom!#9]<bool!#6K=3eqb!uT\7CatExec6wbytes!#:K:?!s<26BvBase=Z_to_le_!sc%!}i^9!#3|$Tac6reg_inK!#=+@2!sFB1K!vmA2!|4v7ITM_map!#4ie6mapped!spf9!s7$_ou!~vw3ITWC!#>>7notK!#CTB2!#5Xwlen!vUf4cell!sn`SymAux6fcellsK!#?::!#@x<>pow_pos_nonnegI!#>P<!~y=:pow!sf&C4!sJ&9micromega9SatDivModCZ_mod!sP&!sW'!s{;6modulo!#4^;:comparison!ti>7!sL%eI!tf5:ZM!s1';!s\%!wB$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!sR66VarMap1t03!sD@!sbA2I!sD?!v@75Tauto8GFormula08I!ugC7!sQ'0C!su;5eKind!#:Q<uni!t\?4kind!u`8!t|35!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp2!#:B=!v>$!t8J!uyG6!t\E3!smF3!x_<8B!sJ&!sH6!{l-CZ!sT$Checker_sound!#<xA1!sxA=!sx0!sR6!{d&4f!zO5!#6e%or00!#F9q3SHB!#51;8eqb_spec!|-<7reflect!#X_-5Lists7ListDef6Forall02I!#9zaEx28sidecond00C!stgc_denot!#Cuh3mkEC!vF;3app!#E+iNoVal!#Eyi2F0!usjF0'K!xOo1K!#\\?5Instr;branch_!sX$5K!#V&h4e!#5I%!tNR2!tNp1!vlp!v:q:!stp9!stp3!#:%C!#A<%4!#9_=3Pol!#o1>1Z!t6M5!sOK7!#;@D4!#<VH!#>ZE!t;F5!#_bjed!#Vjm9!#:V$Sym6sh0_rdK!#<c?!#FK/3!#Y1d3rdn!#OuC1!#V{Rbytes_le_to_Z!#Q=78eq_ind_r!#Oxe;u16_read_at!#LD<add_0_r!#=mB1!#<we9scs!#<xn=!tj%_of_rev!#Qh73and!u2a!t=,7pins_okI!#4vn0!#EC<pro!u2b!}T/vv!u|i8vb_go!#@$k8f!sup7rg!su$!#E[e6region00K!srm1!#W{Bdiv!#W{I7div_mo!$$}<=mod_pos_boun!sMBneg!sM25!tj$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#N}E7!#Ln75False!#Irg7flat_ok!#I#<snd!t6f6sok!t5@fst!#8|J>Riscv!sE+8store_ok!#]v<to_na!#6Si>symex_!tC+!x35;ZifyClasses;rew_iff_rev!x:3Peano2le!#Z47!sk/5mkrel!uU=of!uU$!sF24Znat5Nat2Z6inj_le!#y^@;bv_unsigned!t_B7!uL&!sMB9and_morph!sOB6eq!su%!#>06!v\%fl!sjCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!wXE!#R#k8!#79%!#80\!#uu,6acc_in!sqg<rng_acc_litZ!ua_7!ua%F7accs_ok!srg8run_accs!$0/y4itC!#AMi4RVal!sqi;entry_state!#6I;6length!w+g<symexF!#a+%!#8Td9sym!u4%01!#?hfs!v-$!#?hh!sr&!tfg!u]-!#=:f3run!$<V=N00!#8#@5bv_eq!#>kfreg!}wc!w5+_reg!#FSjchang!#|K`!st-sr_pi!$3va!st%5sr_i!#Auginv!w?i4s_pc!snf9mem!#Qbd!vF+_log!#>=76!#UG$!#|]9x01C3!{b%7tactics<f_equal_hel!$Auz9KCb_frame!#WK;tra!yYh6s!$7i$!{Ah:!$0X$_sub".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac acc_base x := lazymatch x with | ?v + _ => acc_base v | ?v - _ => acc_base v | ?v => v end.
Local Ltac acc_lit z := lazymatch z with | Zpos _ => idtac | Z0 => idtac end.

Local Ltac dlia :=
  repeat match goal with
         | |- context [?X / ?d] =>
             lazymatch d with 2 ^ _ => idtac | Zpos _ => idtac end;
             lazymatch X with context [_ / _] => fail | _ => idtac end;
             generalize (Z.div_mod X d ltac:(lia)) (Z.mod_pos_bound X d ltac:(lia));
             generalize (X mod d); generalize (X / d); intros
         end;
  lia.
Local Ltac acc_side := lazymatch goal with |- context [_ / _] => dlia | |- _ => lia end.
#[local] Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in ?RNG (?a, ?n) =>
    lazymatch a with
    | zw (?X / 2 ^ 3 + ?c) =>
        first [ match goal with
                | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
                    let b := acc_base P in is_var b; lazymatch X with context [b] => idtac end;
                    eapply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len _ n);
                      [exact H | reflexivity | acc_side | acc_side]
                end
              | match goal with
                | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
                    let b := acc_base P in acc_lit b;
                    eapply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len _ n);
                      [exact H | reflexivity | acc_side | acc_side]
                end ]
    | zw ?A =>
        first [ match goal with
                | H : rng RNG ?lo ?len |- _ =>
                    lazymatch lo with _ / 2 ^ 3 + _ => fail | _ => idtac end;
                    let b := acc_base lo in is_var b; lazymatch A with context [b] => idtac end;
                    eapply (rng_acc_litZ RNG lo len _ n); [exact H | reflexivity | acc_side | acc_side]
                end
              | match goal with
                | H : rng RNG ?lo ?len |- _ =>
                    lazymatch lo with _ / 2 ^ 3 + _ => fail | _ => idtac end;
                    let b := acc_base lo in acc_lit b;
                    eapply (rng_acc_litZ RNG lo len _ n); [exact H | reflexivity | acc_side | acc_side]
                end ]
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
Local Ltac obF_acc0 :=
  unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn; try symexF_acc.

Local Ltac ob_isZ T :=
  lazymatch T with
  | ?A /\ ?B => ob_isZ A; ob_isZ B
  | @eq Z _ _ => idtac | ~ (@eq Z _ _) => idtac | Z.le _ _ => idtac | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac | Z.gt _ _ => idtac | rng _ _ _ => idtac
  end.
Local Ltac ob_keep :=
  repeat match goal with
         | H : ?T |- _ => lazymatch type of T with Prop => idtac end; tryif ob_isZ T then fail else clear H
         end.
Local Ltac obF_acc := first [ solve [ ob_keep; obF_acc0 ] | obF_acc0 ].

Local Ltac obA1 :=
  first [ solve [ ob_keep; cbv beta iota; symex_cbn; symexF_acc ] | (cbv beta iota; symex_cbn; try symexF_acc) ].
Local Ltac obS1 :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac obT := lazymatch goal with |- ?G => change (@id Prop G) end.
Local Ltac obGA := lazymatch goal with |- @id Prop ?G => change G; obA1 end.
Local Ltac obGS := lazymatch goal with |- @id Prop ?G => change G; lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end end.
Local Ltac obGC := lazymatch goal with |- @id Prop ?G => change G; symex_auto end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Lemma zw_not_both : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.lxor x (-1)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (2 ^ 64 - 1 - x).
Proof using.
  intros x. rewrite Z.lxor_m1_r. unfold Z.lnot. apply zw_eqm.
  replace (Z.pred (- x)) with (2 ^ 64 - 1 - x + (-1) * 2 ^ 64) by lia. apply Z_mod_plus_full.
Qed.

Lemma mod2_of_mod16_both : forall s k, s mod 16 = 0 -> (s + 2 * k) mod 2 ^ 1 = 0.
Proof using.
  intros s k Hs. change (2 ^ 1) with 2.
  apply Z.mod_divide in Hs; [| lia]. destruct Hs as [q Hq]. subst s.
  replace (q * 16 + 2 * k) with ((q * 8 + k) * 2) by lia. apply Z_mod_mult.
Qed.

Definition IT_CL0 : Z := (addr! (AddrAU.f_inflate_table + 0x15c)).
Definition IT_CLH : Z := (addr! (AddrAU.f_inflate_table + 0x188)).
Definition IT_CLX : Z := (addr! (AddrAU.f_inflate_table + 0x208)).
Definition itC1 : cfg := CFG [] [] [EVar 1%nat] [IT_CLH; IT_CLX] [].

Definition KCb (spb s1 pb S lo codes F cty : Z) (regs : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw spb /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw s1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pb /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 808) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 168 + 2 * lo) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cty
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (F + 32) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw codes /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw F.
Definition kcb_list : list reg := [2; 9; 19; 20; 21; 22; 23; 24; 25; 27]%bv.
Definition kcb_kept (L : list reg) : bool := forallb (fun k => negb (reg_in k L)) kcb_list.

Lemma KCb_frame : forall spb s1 pb S lo codes F cty regs R L,
  kcb_kept L = true -> KCb spb s1 pb S lo codes F cty regs ->
  (forall r : reg, reg_in r L = false -> getr R r = getr regs r) -> KCb spb s1 pb S lo codes F cty R.
Proof using.
  intros spb s1 pb S lo codes F cty regs R L HL HK Hfr.
  unfold kcb_kept, kcb_list in HL. cbn [forallb] in HL.
  repeat match type of HL with
  | (negb ?b && _) = true => let H := fresh "Hk" in apply andb_prop in HL as [H HL]; apply Bool.negb_true_iff in H
  | negb ?b = true => apply Bool.negb_true_iff in HL
  end.
  unfold KCb in *.
  repeat match goal with |- _ /\ _ => split end;
  match goal with |- getr R ?k = _ => rewrite (Hfr k) by assumption end; tauto.
Qed.

Lemma itm_count_n_bound : forall n lens lo j, Z.of_nat n < 65536 ->
  0 <= arr_get (itm_count_k lens lo (Z.of_nat n)) j <= Z.of_nat n.
Proof using.
  induction n as [|n IH]; intros lens lo j Hn.
  - rewrite itm_count_k_0 by lia. rewrite it_zero_count_spec. lia.
  - rewrite Nat2Z.inj_succ, <- Z.add_1_r, itm_count_k_step by lia. cbv zeta. rewrite arr_get_set.
    destruct (_ && _); [| specialize (IH lens lo j ltac:(lia)); lia].
    pose proof (IH lens lo (arr_get lens (lo + Z.of_nat n)) ltac:(lia)). rewrite wrap16_id by lia. lia.
Qed.
Lemma itm_count_k_bound : forall lens lo k, 0 <= k < 65536 -> forall j, 0 <= arr_get (itm_count_k lens lo k) j <= k.
Proof using. intros lens lo k Hk j. pose proof (itm_count_n_bound (Z.to_nat k) lens lo j ltac:(lia)) as H. rewrite Z2Nat.id in H by lia. exact H. Qed.

Section Walk.
Context {M0 : word -> option byte} {S lo codes pb F s1 spb cty : Z} {lens : arr}.
Variable B : itb M0 S lo codes pb F s1 lens.
Local Notation IM := (ITMEM M0 S pb F s1 32768).
Local Notation KC := (KCb spb s1 pb S lo codes F cty).
Let HS := ib_S _ _ _ _ _ _ _ _ B. Let HF := ib_F _ _ _ _ _ _ _ _ B. Let Hs1 := ib_s1 _ _ _ _ _ _ _ _ B.
Let Hpb := ib_pb _ _ _ _ _ _ _ _ B. Let Hlo := ib_lo _ _ _ _ _ _ _ _ B.
Let HdSF := ib_dSF _ _ _ _ _ _ _ _ B. Let HdSs := ib_dSs _ _ _ _ _ _ _ _ B. Let HdFs := ib_dFs _ _ _ _ _ _ _ _ B.
Let Hblens := ib_blens _ _ _ _ _ _ _ _ B. Let Hl15 := ib_l15 _ _ _ _ _ _ _ _ B.

Context {RNG : footprint} {FPI : itfp RNG S F s1}.

Local Ltac mlia := Z.to_euclidean_division_equations; lia.
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    first [ sep_solve
          | match goal with H : getr ?rs ?i = zw _ |- getr ?rs ?i = zw _ => rewrite H; f_equal; lia end ]
  end.
Local Ltac brc :=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
  rewrite ?Z.mod_small by lia; lia.
Local Ltac guards :=
  lazymatch goal with
  | |- @ex _ _ => idtac
  | |- _ => first [brc | mlia | idtac]
  end.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.
Local Ltac kcb_destr HK := destruct HK as (K2 & K9 & K19 & K20 & K21 & K22 & K23 & K24 & K25 & K27).

Definition SVin (SV : list (Z * nat * Z)) : Prop :=
  forall e, In e SV -> let '(o, w, _) := e in 8 <= o /\ o + Z.of_nat w <= 152.

Definition CLk (regs : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (2 ^ 64 - 1 - (F + 32)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (2 ^ 64 - 1 - (S + 168 + 2 * lo)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (2 * codes) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 16.

Local Ltac clt_sw := try side; try sh_rd; try symex_read_auto; guards.
Lemma blk_CLT : forall i m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> 0 <= i < codes -> CLk regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 168 + (lo + i) * 2) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 168 + (lo + i) * 2) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (2 * i) ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs (((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x188)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if codes - i =? 1 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x208)) : word) else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x188)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ m' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (F + 32 + 2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get lens (lo + i)))
                    (Z_to_le_bytes 2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get cnt (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get lens (lo + i)) + 1))
   /\ KC R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 168 + (lo + (i + 1)) * 2) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 168 + (lo + (i + 1)) * 2)
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (2 * (i + 1))
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [5; 6; 10; 11; 12]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI HF HS Hblens HdFs HdSF HdSs Hl15 Hlo Hs1.
  ltac2:(KReplay.run1z (kr_t_It6a_1 ()) [] "#7l_p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp'2p'3p'4g0000p,3RNGp,1Sp,1Fp,2s1p,3FPIO5g001GS1!sI-g002OS11g002mS12Q!s%$g003RS13Q!s7'!s%-3Q13g0047S14O1O1S15O1S16O1!s$,S17!s1,8O!sV$\!tf>Q!ta'g0064S19g006QS1:!tq&6nS1;Q11!tO$!tD&<!s6$3!s6+=O2S1>O2S1?!sP'!s%M3!s%I!u`$@!t>%A!ug/!s$GS1B!s,%CO2S1D!ts$7O1S1E!v?$7K!v?Gp,1F!uU7!wq%!v%&FO1S1GO1S1H!tI'IO1S1J!t7$8b!t7GQ19Q!wF$FQ!vt%KQ!u/%L!tM$HO1S1M!sv$::!u/I2s1!w_@!u3&NO1S1OO1S1PO1S1QO1S1R!sA%SO1S1T!tC$;R!u;I!t>>S!s{%U!wh/VO1S1WO1S1Xg00<iS1Y!ycL3!wL'3!s2-!sA+!uT&ZO1S1[O1S1\O1!s$GQ1XO2!ui$=F!w~M!u':3!s+-!s82!w=$]O1S1^!t]?S1_!x~&`!x~$!t7-3Q!z7%aO1S1b!sU$3g00>^S1cg00?<S1dg00?_S1eQ1RO1S1fO1S1gg00@=S1hQ1dQ1eQ1O!t7%iO1S1jpB1000S1kg00@_S1lQ!s%&cQ!s}$B3S1mg00BSS1nQ1n!s<%C3S1oO2Q1cO2O1g00CR!t%$!to$pQ1gO2S1qg00D>S1rp,3spb!vn&2pb!w$%2lop,5codes!w5%3ctyf0O9g00EYS1sp,2M0!sR&!s[$F!{K,!y_$tf8f7f6f5f4f3f2O=g00G2S1ug00GMS1vg00GiS1wf:O2S1xg00HGS1yf:!tG'O2O2g00Hcf3!u=$JCS1zQ!vQ$J]S1{f4g00KdS1|Q1p!tG$!~U$}g00LGS1~g00LcS20!sD$}O2dO3S21!sz$MFS22!yD$9p,1S!yH13!so%23!xf+24O2S25g00NPS26!s\$2lof<O2Q1<O2O2O1O3Q!tl$Q1{f5Q!tb,FO1S27Q1~Q!tX%27!tX&8O2Q!tS%25Q!s{-=!s{:6!s{-[O1S29!s{-9!s{&:!s{%26Q1<f>!si%g00Nm!wv/!xJ/!x'/p,4lensp,1BQ1tf>f=f<f;f:f9f8f5OBg00PIS2;g00QRS2<f>Q25Q1<g00RmS2=Q2=g00SLS2>!vU%!#:''I!s6%@g00SkS2AQ1c!t;&O2S2BO7g00UC!trV?!tt06OBQ!yw$V]S2CQ2<f?!xM%8O4Q1uQ!s:&!xd%!#9A$QO1S2DO2S2EQ2DO4!sJ7!y,%!#4b&2S2F!sQ$O2O2!s|,@!t86@Q!s|1@Q!sa+g00X1S2GQ1qQ1qQ2GQ1k!s%$ug00XKS2HQ2<!#>V'YYS2Ip,2fxf<!xu$f!#5;H!#7=,!{5'S2J!{>,KO!#5;42LQ1~O3S2MfCg00Z`S2NO5Q!tN'1g00\:S2O!}@%\ZS2PQ1Y!wt'fD!#5n%4O1O2!tzC3Q!tQ9Q!tQ&RQ2Mn010!s#$20000f0Q2NO5!w+%1zQ1kf0g00]7S2SfC!|_'E!{h%Q!z$/!|o+DO2O3S2T!|q%g00^?S2UQ2?!sa$AQ1cfBQ2TO3!u>,O2O3O3!tA$!#6/O1O9S2V!ty'!}}$1!}}'}!uZ&WO2S2X!~i7Q19fD!tS,S2Y!~y-S2Z!t`&!t$327!t$&[O2S2\Q!sO=9!sO&]O2S2^!#3?'Q2Y!#4'&dQ1pO1S2_Q1zQ2Og00_<S2`!w:$`IS2aQ2_Q2[Q!s/%!#4O+ZO1!t&$!s?&2W!sH4a!sH2]g00`iS2bQ2_O1O3!s$'S2c!|<$aIS!#59$e!u?,3f!v5$fQ1{f>f1O2O3!#;y$i201rpB1120!vL$!s$&i212m'pB0121O2i221R!s3$2O2f0!}Z&B!}~6C!}~2C!}~,!sK,D!sK2D!sK'Q!~D7Q!~?-!|j+@Q2MfGQ!|~1Q!|y$Q!|t1H!|t0!|6JQ2SfG!|1HH!|1%g!z%%Q!|+2FQ2g!|+9!{R/!{:=H!{:/h!{:0i!zi/2\Q!s72!zb/h!zb&2_Q!y&+!xy%B!xy/!xt5!xn'!xi4F!x02G!x0'g00ai!#:<UHfGfFfEfDfCfBf?!#:<&cDS2jfH!z#'!vX%!s7%FQ1JO3!s4&2s1Q1TO3O!#9_&jfI!s[3I!s[0I!s[/!z6MEQ2MfL!z6GM!z6[L!z6HM!z6%k!z69KQ2k!z6_M!z6/l!z60m!z63m!z6<l!z6<G!z6UjfK!x@3L!x@0L!x@0!sH%M!sH0M!sH,!x`MIQ2MfP!x`GQ!x`[P!x`HQ!x`%n!x`9OQ2n!x`_Q!x`/o!x`0p!x`3p!x`<o!x`<K!x`WO!x,0P!x,,fHQ!#Mo=tfQfPfOfNfMfLfKO=!#3S$dNS2qg00e[!s[5O4S2r!sw$fR!uT&gg00g2S2s!u>$j!sC%0O1g00gKS2tQ1iO1S2uO3O1S2vQ!sO'fTf1O1Q!s?%!#<S&31x!uk$!wX%;Q2<fR!#Mi:!s+%[O1S2w!#Cu/2S2x!w,$!#]Q4!#T<,S2y!y&&PO2O7!wp'cg00gmS2z!s@&Q2y!u_&c!s+$vQ1wf0O2S2{Q1yf0Q2yO2O2S2|!sE+!s}&Rf1O3S2}O2Q1yQ2}!#Vz$2!ua'41i!ua$4!uaB!#H++O2S2~!sB$NO1S30Q2=!s%$?O1S31O1S3!#V?1!s/+b!v>01S33!{u'!uq0Q!ul%OO2Q33!ul/!ub'33!ub$34!ub3Q!ub$35!ub%35Q1;!wH$DO2S36!um,!uh52E!wq-PO1S37!sz'!tj7QO2Q37!tj87!tj%8!tj3S!tj%9!tj&9Q1t!t_6g00iES3:!wN1JO2S3;!w/'!s%$32O1S3<O1S3=O1S3>O1S3?fNO5Q1uQ!sg&!|D$Q32fMO5g00jMS3@Q2<!|R$fRfL!#OR$!s$7!#6pLNQ2MfU!#6pFV!#6pZU!#6pGVO2O3S3A!u7$!#6p3TQ3A!#6p^V!#6p,3B!#6p-3C!#6p1!s72!#6p,3B!#6p;P!#6pTqQ!#5[&T!#5[&Q!#50-W!#503!#5'2UQ!#4Q'!#45'SO2S3D!{Y5!s>$E!#46-!#3r4U!{J%FO2S3G!{M$F!#3u/!}-3UQ2~Q30Q32Q!~j+R!|~7R!~j1!~X5T!tH%H!|l&HQ!~M?U!~M,!~E+TO2S3I!tH5!s>$J!~K/!~95V!tK%KO2S3L!tN$K!~<9!}N&UQ3;Q3?fQ!}c/U!}c+PO5Q!}^-UfO!}^>!xe5X!xeDV!xe0!ul13J!xQ5!uK,!x:>V!x:0!yX13E!x+5!y7+!wp?V!wp6U!y77U!#770!wj5W!wj%M!y7&M!wg@V!wg&R!wg/V!wg+Q!wg1VfP!wg;!#6ELRQ2MfY!#6EFZ!#6EZY!#6EGZ!#6E$N!u7$!#6E3XQ3N!#6E^Z!#6E-O!#6E/P!#6E2P!#6E;O!#6E;T!#6ES!|L2Z!|LDY!#635WO2S3Q!zU5!s>$R!#63@Y!zX%SO2S3T!z[$S!|w@Y!#635V!{z7V!#63BX!tH%U!{z&U!}A@Y!}A6XO2S3V!tH5!s>$W!}GAZ!tK%!sQ$Y!tN$X!}J@Y!}J&U!}J/Y!}J+T!}J1YfS!}J<!uI+Z!#5^0!u?03W!#5^5!tv+!we>Z!#5^0!y'03R!#5^5!xb'!wC?Z!wC6Y!xb7Y!#5^B[!w=%Z!xb&Z!w:@Z!w:&V!w:/Z!w:+U!w:1ZfT!w:9!#5\LVQ2Mf]!#5\F^!#5\Z]!#5\G^!#5\$[!u7$!#5\3\Q3[!#5\^^!#5\-\!#5\/]!#5\2]!#5\;\!#5\;X!#D{T!y}$\!#515ZO2S3^!z$5[O2S3_!#51@]!z'%`O2S3a!z-$`!|J@]!|J1!tD6Z!#5&B\!tA%b!{F&b!|e@]!|e6\!|e7\O2S3c!|hA^!tH%dO2S3e!tK$d!|k@]!|k&Y!|k/]!|k+X!|k1]fW!|k:!ty+3c!#4a5!tX+!w=>^!#9H5[!u}13_!#4h5!xA'!w%?^!w%6]!w%7]!#4hB_!v~%f!xH&f!v{@^!v{&Z!v{/^!v{+Y!v{1^fX!v{7!#4fLZQ2Mfa!#4fFb!#4fZa!#4fGb!#4f$!#oG9`Q3!#oG_b!#4f-!#oG/3!#oG23!#oG;3!#oG<\!#CDT!yX-^O2S3j!#4@@a!y[%kO2S3l!y^$k!|%@a!|%6^!|%2j!#4@@`!tA%m!zv&m!|=@a!|=6`!|=7`!|=Cb!tE%nO2S3o!tH$n!|@@a!|@&]!|@/a!|@+\!|@1af[!|@8!w>/!tE,!w#>b!w#6_!ug7_!#8H6!x2+!vr?b!vr6a!t17a!vrCc!vr%p!x9&p!vo@b!vo&^!vo/b!vo+]!vo1bf\!vo5!#4/L^Q2Mfe!#4/Ff!#4/Ze!#4/Gf!#4/$q!u7$!#4/3dQ3q!#4/^f!#4/-r!#4//s!#4/2s!#4/;r!#4/;`!#4/T!#3l6d!y>%tO2S3u!yA$t!{k@e!{k6b!z`7b!{k8!t1'!{k?e!{k6d!t17d!{kCf!uS%v!{k&v!{k@e!{k&a!{k/e!{k+`!{k1ef_!{k6!u:+f!vE6c!u:7c!#DTBe!u:%w!u:&w!vY@f!vY6eO2S3x!tH5e!v\Cg!tH%y!tH&y!v\@f!v\&b!v\/f!v\+a!v\1ff`!v\3!#3GLbQ2Mfi!#3GFj!#3GZi!#3GGj!#3G$z!u7$!#3G3hQ3z!#3G^j!#3G-{!#3G/|!#3G2|!#3G;{!#3G;d!#N8Yh!#Lh0!yp6f!{:Ch!yp%!#x7%3}!{:@i!{:6h!|Y7h!{7Cj!tE%~!tE&~!{7@i!{7&e!{7/i!{7+d!{71ifc!{74!tm2g!v4Ci!tm$40!tm%40!v4@j!v46i!v47iO2S41!v7Ak!tH%2!tH&2!v7@j!v7&f!v7/j!v7+e!v71jfd!v71!~FMfQ2Mfm!~FGn!~F[m!~FHn!~F$43O!~F8lQ43!~F_n!~F-44!~F/45!~F2!s72!~F-44!~F<h!#KpY41!zmAl!yK%6!yK&6!zm@m!zm6l!zm7l!}{Cn!tE%7!tE&7!zj@m!zj&i!zj/m!zj+h!zj1mfg!zj2!ur;m!tS%8!tS&8!ur@n!ur6m!ur7m!urCo!tE%9O2S4:!tH$9!uu@n!uu&j!uu/n!uu+i!uu1nfh!uu/!}_MjQ2Mfq!}_Gr!}_[q!}_Hr!}_%;O!}_8pQ4;!}__r!}_/!$[~-S4=!}_3=!}_<<!}_<l!#IHV!zZ%!x|+!zF?q!zF6p!zF7p!zFCr!zF%>!{e&>!zC@q!zC&m!zC/q!zC+l!zC1qfk!zC0!u4+r!u46q!u47q!u4Cs!u4%?!u4&?!u4@r!u4&n!u4/r!u4+m!u41rfl!u4,!|OMnQ2Mfu!|OGv!|O[u!|OHv!|O%@O!|O8tQ4@!|O_v!|O/A!|O0B!|O3B!|O<A!|O<p!#FPYt!yq6s!yq7t!yqCv!yq%C!yq&C!yq@u!yq&q!yq/u!yq+p!yq1ufo!yq-!tg2u!tgCw!tg%D!tg&D!tg@v!tg&r!tg/v!tg+q!tg1vfp!tg'!{XMrQ2Mfy!{XGz!{X[y!{XHz!{X%E!{X9xQ4E!{X_z!{X/F!{X0G!{X3G!{X<F!{X<t!#hT_w!yLCz!yL%!$9a%4H!yL@y!yL&u!yL/y!yL+t!yL1yfs!yL+!tM;{!tM%I!tM&I!tM@z!tM&v!tM/z!tM+u!tM1zft!tM%!zqMvQ2Mf}!zqG~!zq[}!zqH~!zq%J!zq9|Q4J!zq_~!zq/K!zq0L!zq3L!zq<K!zq<x!#@tW!y24}!y2%!$;'%4!$;'@}!y2&y!y2/}!y2+x!y21}fw!y2'!wE6p+01@O2O3!|V$!tZ$~f0!s5$p,6Hb!sR3BO2S4Ng00kWS4O!s[+!sm$!t/14NO3S4PO3S4QO2!}`%f0Q4QO3S4ReQ4Rg00l1S4SQ!%2\%!$P}$!%1G$4TO1S4UO2S4VQ1yQ1w!x$$S4W!vV&4!$5S%1w!$P:%!sS%X!vS'S4Y!s/'Z!sY&!sg%[g00lYS4\g00m5S4]!sc%f1O3pB0000i252Ha!wx$5S4^Q4[Q4\!tD'X!w[05S4_g00mYS4`p,1SQ37O2S4a!sT%p,1SO2S4b!sc&37O2!s1%g00nJS4c!sZ-d!t#-!u+$eQ!sz$F!$Rc$4f!sz+FO2S4g!yU'!sC$h!tm'c!sX-i!sx3j!sx$2s1!sG&k!sy'2s1O2Q!sl0!sL,l!sm3mf4Q4Og00njS4ng00oPS4o!w#'O2Q4WeS4pO1S4qQ4Yp-0!s%+Q1c!s%32ag0101S4rg010]S4sg011IS4tQ1cg0122S4u!sO$!$SD$?O1S4vO1S4wO2S4xQ!sO$Q!sJ%3!xP$y!s4&2>O2S4zO3S4{O3g012[S4|O2S4}Q2aQ4rQ4s!se04vO2S4~!sy12O2S50Q!sn$51O3Q!si$52!si&!s/+!s{,}!sA3!sJxbQ4r!$tE-!s$9Q1m!sN$g013GS5!~E$!s+$g013eS54Q1cO1f2!s;+4CS55Q1cf6O2S56f6Q!sJ&O4S57O4f1!sQ%Q!sL%4O2S58f3!s5&5O2S59O4S5:O4S5;g014aS5<!sh$g015?S5=g015cS5>!s;'6NS5?g016mS5@Q5@g017MS5Ag017mS5BQ!sQ&Q5?Q!sG$Q!sB$8QS5C!sB:95S5D!uG%9`S5E!z'$wO2S5Fg01:CS5Gg01:jS5H!sA$!%:O%2S5IO4g01;MS5JO7S5KQ!t29Q!t,$Q5Ig01;mS5LQ!sp&GO2S5MO4Q5JO7O7Q2tQ5@O1Q5=!ty:<TS5N!t19!tH>g01=8S5O!tS$!tH%FO2S5PQ!uc&JO2S5QO3S5RQ5G!sJ'!wf$S!tl&!uQB!t&%S!sw'TO2S5TO3S5U!sw$P!uZ+S5V!u]BQ!uXVQ!t6&!u/%3!wg+W!u4OW!u4'8O2S5XO3S5Y!s|$S!u4-Z!u4x!w=%!t|JY!vq4[!tcDB!tcVF!vq-!}q$\!tA&S5]!sxY!w-%\Q5MO3!t'$!w6$2@O2S5^!t'+_g01=[S5`!sq7f8O6S5a!|=F!uk\L!x`,S5bQ!tV:9O6S5cO7S5d!tW~!xT'S5e!tW;:O6S5fO7S5g!tW~!zZ'S5h!tW;;O6S5i!w^/!z4]!y@+IO3S5j!|#Ij!tx$^!|#-kO8!s$1g01>?!sj,AO2S5lg01>af0f2Q4OQ2Og01?SS5mO2S5nQ!%2X%1@3f0f2O2Q5mO3dg01@_!|$$wf1O3O4S5oi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1pB0129i2:4__x!#Is$:i2;4__x3!s4$;i2<4__x4!s4$<i2=4__x5!s4$=i2>4__x6!s4$>i2?4__p!sz%?i2@4__p!sz%@i2A4__p!sz%Ai2B4__p!sz%BS5p!#BYA!#KJ&f1O2S5qQ1yf1f5O2O2g01A>S5r!sF$9f4!#9E%sf5!#F@%9f5!#8`%t!#>A$uO2S5vQ!sY+6!sE&wf4!sY+4!#7,%xf6O2O2S5y!sV0!t1$z!t11!sV${!#?r$|O2S5}!u+,!tF$~!s6'9f4f9O2Q2@O2f:!#T7'yQ1wf9O2S60f<O2S61Q1uQ60f>O2S62!s3&@O2S63!#NS+19f8!s\%!u4$yQ64!t#$!#G10!s+J129!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$BS65f0!uV+!%&t&2Q4X!#Mf&Q4dQ1wO3S66O2S67!sS/F!vp$!sS0i!sS&8O2S69!sS-!$~-%!sT1l!sT&:O2S6;!v;+!#Un&O2S6<Q1v!s6'!$zg&6=!%3P,s1!$~9$1Sp+01J!#UH%p,4HdFs!s,$S!s,&Fp,3Hlop,3Hs1p,2HFp,2HSOBi2C7__arith!|s$Ci2D7__sat20!s7$Di2E!s7%16!s7$Ei2F!s7&7!s7$Fi2G!s7&8!s7$Gi2H!s7&9!s7$H!sp'I5heq_c!s5$I!yZ&!#M'$P!#TJ%P!$8_&,4Hl15p+01CQ!#Ri1A!#Sr;CO2O3S6>O3S6?!#Ru'1Q6?O3S6@eQ6@Q4VQ4ZQ4^Q4_Q4aQ4eQ4fQ4jQ4kQ4mQ4qQ4Y!}x&!#I{%!#I[&!#Hh/!wR$Af1!#I6,6BQ!#HY%!#9DR]!#7MA\Q5LQ5I!#7M+6C!#9%'6CO8Q5lQ5o!#6D$!#68$!#6/$!#6#$!#5w$!#4D+!$}%%f1!}}'!#4K&2!#Xc1!|g&f0!z1++01K!#Wz$3!yD%!xG%!y-%!x{%!xp%!xe/!x\,vQ6>Q11Q1@O1S6DO2!xH3B!xH<D!#]1$S6E!xE+2Q6EO3S6FeQ6F!xEG!#7N%!xE4!x?$1O2S6G!x0D!wnC!#C%&6DO2S6H!#>B&6I!#?PZ]!#>{:3O6S6!t&$K!#>~C]Q6IO7S6LO8!yDH?!#:q&vf0!uA&M!y@%f2!}m-!{l%NQ1vf2!sM$!#7h3!y['?f0Q1y!xL<L!}n%O!~[$Q6Of8f9O4!yySi2J2H!#4d$Ji2K1!sC%K!{I'vf1!uB&PO2S6Qf4f!z?'6>!yl/>O3S6ReQ6R!#33J!yi3!y_E6L!w{F!~tG!z+$37O2S6!#HR'6TO7!xVCS6U!~n,6M!~h0!sv&V!~l1S6Wf0f:f8O2!w`Mi2L7heq_len!s7$L!t71!#e_$fz!%S-Q{O!#<N$zQ!%O?$|!%P7&<!%QX$6XO2Q22!sy%O1!#hH-!sT/1Q1]!%Pe%S6Y!sY&2s1!sX@3!s[$!s]+Z!s]'!t7?M!sS&[!sS$g01AXS6\!t5?23!t0+]!s[$Q2xO1S6^!th>b!sY+_O!%ab1<!vh$!#?$$`O1S6a!uXAa!uX-b!vj'cty!v8@\O1S6c!s\&d!u+&EO1S6e!u_>w!t7+f!t7&!#A8%!t9$!tn:3Q1ZO1S6g!tv-h!se&1FO1!%Ls$!s$/!#qrK!#k3%Mp+01!%SbFp+01!%SeZ!t2&!#q~/f!}2$i!#qe/f6!#qZ[!tm$!#q],6jO!#q],6k!#q]1!s72!#q],6j!#q]:p+01!%SJR{!xI,~Q!}e@!wV%!}U?!sH&!}@>!sH&!}5%Q!}05!sF&]O2Q!|p3!sA&_O2Q!|C3!sA&!|-?!sI&dO2Q!{k3!sA&!{[>!sH&!{>B!sy2A!vIDA!vIDA!vIBA!vI=A!vI=A!vIEA!vI=A!vIDA!vIA!~_PD!~_&K!~_JL!~_^K!~_3!$?92f:!~\`L!~\/!%Wm/6!%Wm26!%Wm;6l!~\?F!$,1W!x#'C!zqDD!zqDD!zqBD!zq=D!zq=D!zqED!zq=D!zqDD!zqB!sw2E!u}DE!u}BE!u}=E!u}=E!u}EE!u}=E!u}DE!u}?!}nPH!}n&O!}nJP!}n^O!}n3?O!}n2>!}n`P!}n/n!}n0oO!}n2!s71!}n/n!}n?J!}n`G!zMDH!zMBH!zM=H!zM=H!zMEH!zM=H!zMDH!zM@!su2I!uYBI!uY=I!uY=I!uYEI!uY=I!uYDI!uY=!|~PL!|~&S!|~JT!|~^S!|~3CO!|~2B!|~`T!|~/p!|~0q!|~3q!|~<p!|~?N!|~`K!z%BL!z%=L!z%=L!z%EL!z%=L!z%DL!z%>!ss2M!u7=M!u7=M!u7EM!u7=M!u7DM!u7;!|8PP!|8&W!|8JX!|8^W!|83G!|83F!|8`X!|8/!%#U/6!%#U26!%#U;6r!|8?R!|8`O!y_=P!y_=P!y_EP!y_=P!y_DP!y_<!sq2Q!tr=Q!trEQ!tr=Q!trDQ!tr9!{QPT!{Q&[!{QJ\!{Q^[!{Q3K!{Q3J!{Q`\!{Q/t!{Q0u!{Q3u!{Q<t!{Q?V!{Q`S!yB=T!yBET!yB=T!yBDT!yB:!so2U!tUEU!tU=U!tUDU!tU7!zoPX!zo&_!zoJ`!zo^_!zo3O!zo3N!zo``!zo/v!zo0w!zo3w!zo<v!zo?Z!zo`W!x}EX!x}=X!x}DX!x}8!sm2Y!t0=Y!t0DY!t05!z,P\!z,&c!z,Jd!z,^c!z,3S!z,3R!z,`d!z,/x!z,0y!z,3y!z,<x!z,?^!z,`[!xX=\!xXD\!xX6!sk2]!skD]!sk3!yCP`!yC&g!yCJh!yC^g!yC3W!yC03B!y7Vh!y7/z!y70{!y73{!y7<z!y7?b!y7`_!x/D`!x/4!xr2a!#tK+6gO1S6|!#tA%}!s]$Q1Y!s%$;!$_1&RO1S6~O2S70!v<-71Q2EO2S72O1S73!t5@16O1S74!t5%75!t5&w!tk?6D!sT&6!tc+71Q6`O2S77O1S78!sb=3!&OI%79!sb%!w\$!vN+2S7:O1S7;!vV2a!#wZ0!&bI$7!#}9%7=!sq%3!tJ$>!#E?Wd!|&&k!|&Jl!|&^k!|&3!%i:03O!|&Vl!xl/?!|&/7@!|&2!s72!|&-7?!|&?f!|&Qp+01]!x30cQ!{+$!zN7dQ!z8AdQ!z&$!yo7dQ!ya$!yI4dQ!y-$!x~-!s_2e!tBBe!tB=e!tB:e!tB1!z@Ph!z@&o!z@I20!z@^o!z@3_!z@1\!z@U2!#4-/!%%\/7!%%\27!%%\;7A!z@?j!#7D_g!x^Bh!x^=h!x^:h!x^2!s]2i!sx=i!sx:i!sx/!yVPl!yV%23!yVJ4!yV]23!yV3c!yV1h!yVV4!yV/C!yV0D!yV3D!yV<C!yV?n!yV`k!x<=l!x<:l!x<0!s[2m!s[:m!s[,!xoO20!xo&7!xoJ8!xo^7!xo3!%o503r!xoV8!xo/E!xo0F!xo3F!xo<E!xo>22!xo`o!ww920!ww,g01Bk!w-29O2S7G!uS,g01CMS7H!sj$cQ!sA-3Q2P!s6/2O2!w}5:!w}1OQ!sp+!sN1;!sN-!y_Q7!y_&>!y_8f3!yBR>!yB3!&Y$2fm!uh/!yNT?!yN/I!yN0J!yN3J!yN<I!yN?9!yNR1!wX8<!wX/S7Kg01D0S7Lg01DQS7Mg01E_S7NQ2<!sU$g01FkS7Op+025g01H5S7PQ1cQ2a!t'$!v,2p+02=O2S7Q!ux&S7R!sQ&!uZ$!sF&!s9'E!s/%fl!s-&k!s?&7!sH'77!s/':Q2b!$VY$!&o>$7SO!$yn'g01HRS7T!s0$I_S7Ug01JhS7VO4S7WO3S7Xg01L2S7YQ2dg01M@S7Zg01N2S7[!&RP/!s%k4wO1S7\O1S7]O1S7^O1S7_O1S7`O1S7aO1S7bO1S7cO1S7dO1S7eO1S7fO1S7gO1S7hO1S7iO1S7jO1S7kO1S7lO1S7mO1S7nO1S7oO1S7pO1S7qO1S7rO1S7sO1S7tO1S7uO1S7vO1S7!tZ$xQ7[Q!sJ%yO4S7zQ2aQ7MQ!v2'O@S7{g01P2S7|Q1wO1Q!s-&O4S7}!sT%g01Q@S7~g01RNS80!sz$qO1S81Q1=O2S82Q1C!uz$>!sg083!t='!sp&Q7~Q81Q1wQ2?!sl$tO1S84O4S85!th/Q7ZQ7|!#Mo$86Q!sH%7!sH4[Q!ua$88g01S\Q8!#=a-89O4S8:!tF-0g01TjS8;!s_$sO1S8<Q89O2S8=!u>&>!u>:?!u>7=!u>-uO1S8@O4S8A!tt1{Q!z&%!wU$8BO1S8CQ8;Q7y!t-$<O1S8DO2S8EO4S8FQ2bQ7M!}^$8GO3S8HO3S8IO3S8JO3S8KO3S8LO3S8MO3S8NO3S8OO3S8P!$\612;flO3S8QO2S8R!~u%fkQ8QO3S8SeS8TQ8S!sZ0!$W932>O2S8UO3S8VO!$Ur&mQ8VO3S8WeS8XQ8W!$Uu6SQ1<Q6~O2S8YQ!%5f'6!%g-%1wQ70O!%5[&8Z!s/'[!%4v%!%5F$6~!%5F+pB0125S8\!%5@/!sk,pB1!sF$]!$W@-f3Q4pO1S8^Q8Zf7!s3&_!%2N1!%2Q:!%12-g01V8S8`!s1&aS8a!s1%WBS8b!%'a'!z3$cQ4~O3S8d!sa+W`S8e!s1%XIS8f!t1$<O2S8g!%1w&!w-$hO3S8i!%28/!zG&O2S8j!%2=$8kO3S8l!%2B&8m!ty&8m!%0}-S8n!$`h+;!$`^^g01Y2S8oQ1cQ5MQ5\O3g01YUS8p!%%-&!}#,q!$Yr&8r!$`xCV!$aBZa!%#'^W!%#'+!$~x'8sQ5c!$~X^b!t`YUQ5Gg01Z<S8!xa$!vm&!y0$uQ1eQ4T!~e%v!tx+wQ5fO7O7S8x!t{[e!t{YRQ5GQ!tX-yQ5i!tX%z!$~}}!$l\&S8{!xd_IQ5XO3S8|!u;2}!$g}:<O6S8~!uV$90!uV,!|6AZ_S91Q1cQ8u!|6$S92!t>$!|J$!s+&t!sF&1fO3S93Q8qO3S94!tw'!t}+!%-`$4O2S95O3S96Q!t%,W!#A7%!u<&97!%$8-!$olF!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$Bi2M4__p!$~y$M!#6;D!#EX&f5f!#[q-3Q5vQ1uf!%Jx'9f4f7O!$|>$S98f9O!#Wp&yQ1wf7O2S9!$y9+f7!$~-$9:Q4XO2S9;!$P2$S9<Q1uQ!sP2JO2S9=!sP&>f=!sP%?!t+,6O2S9@!sZ,6!$~H$9A!sZ&B!$FH$Q1v!#JZ%6O!#h=&19!t3%24O!#I;%f!sa$C!t3%DO2S9E!#:7'!s+A!$}P[!s+$Mf0Q66Q68Q6:Q6=!$|+&2loO2S9F!#Iy'!${l+2lo!${q%2If<!${l'!${^7A!$iX$i2N!$zg$3!$nK$Ni2O!s7&1!s7$Oi2P!${u%!${B$Pi2Q!s7&!${B$Qi2R!sY&!$nY$R!s_'S!s=&!$jl$Si2T!s7&!$vZ$T!t@%!$jT$!s+$IQ1vg01[BS9GQ7WQ7yO2Q!s1&x!wG%HeQ!#L9+!s?$zO4S9IeQ7LQ7MQ7XQ7}Q8O!#A3%1w!#@j&!sn'!#C}%2S9JQ9JO3!sv4}O4eS9K!sv,83Q8Ng01\LS9L!sQ'!%&,%Q7R!#_F$!#BP$!#Ak:8YQ8[Q8\Q!#@T0Q8^Q8ZQ!#@F&Q!$pwW!#7%]!%<l'9MQ6!s-$N!#5g+]!$vGP!}2'0O2f!v}$OQ5q!{q4?f0Q67!$o`%HS!$|T/!xx%O!y|%!yq%!yf/!y[%!yP;S9P!wJe!$|$4!%%2$!wI,!vsFX!%9P'!v[9!%V4&8O2f0!uumQ!zAh!zDs6J!#=r^\!#=r$9!#@/19S!#=r:4O6S9T!#Cv/9S!{-J!#;a$!#;>+uf1!#98+0!%5Q+!%+t$!s>&1!#9P%U!%Z929!#8&-!#7p$!xf$!%Z3$!{g,4!xpmV!xpk!#MSCg01]hS9WQ4z!%Wj,z!s/'x!#Li&=O2S9XO3!#L@%O2S9Y!#N=1Q8`!s+$cQ4xO3S9Z!s='e!s+$gQ50O3S9[!#M8$9\!#M3&9]!so&!s/,Y!s/4!sJ~!%XOR!#NiaQ!#Nd+WO3Q8pQ!#NO+9^!#Htz!%PO,S9_Q5aO7S9`!#Oee!%T=\!#:Q&!sSA!#38$!%Sl-9a!tcxR!tcU!%Sl,9b!x$[K!#MIa!#S/39cQ5cO7S9d!#S2_fO7S9e!#Qv]iO7S9f!sgZ9MQ8~O7S9!%Qm,!vEW\!%P?,!#:$&!#Nj$h!#Nj%!vh,!}E$uO3O3S9i!vl+j!xyBiQ5LQ9R!xy-!%Pf3!#OVx!#ONU2!#mw/9l!#;\&wf3O2S9m!#O3$n!%Mc+5!#Na%o!#Mn$vQ5wf5O2S9pO2S9q!sO&9:f3!#<6'3!#<6%rf7O2O2!sI'=!%N}&5x!s?&!tJ+6O2S9s!#OJ,f:!#P}%f<!#Pz0:O2S9tf>O2S9uQ1uQ9tf@O2S9v!sJ,!tK$wfBO2S9x!s{%f9!#Os%9!#Os+9f:f;O2S9y!#os&9z!#c~$9z!sQ%!u=%{O!%>$4!s+M!#PFe7Q69Q6;Q6=Q1yp+02I!$:k,9|!#PK4!sI%!#PP%f<p+02>!%M>ND!#@VjO:Q2GQ1m!'MN$9}Q9!%Sz$zQ1hQ9}O1S9~g01^TS:0!#NK%=!#wm%9GQ!#u,$6Q!#u$78U!w|&Q!#tn1>!#tn4m!s-&lQ!#tE-Q7TO3Q7UQ7VO4S:1Q8!z$$C!#yo$!#fO%4g01_ZQ9}f0O2S:2!#}n%cg01`<S:3f0O1Q9GQ:!#nC+2O3S:4O2i2U2bs!}Z$UO2S:5!#QT283O4S:6!#RL1MQ!#Qf/5Q8Lg01a9S:7Q1cQ7R!uQ$GQ!vl/9~Q!v_+>Q22!'4,$?O4Q:!t\$8!~a&!t~%fnO3!#z$%UO2i2V1z!s3$VS:9g01aWS::!tv+25Q2@Q2BQ7QQ7Rfl!$,U$!#Es~!#Es-!#Eh,~Q4{O3S:;!#Db$:<Q!#ES8!xi$8b!#ib&:=!#Ec$:>Q!%vp+:?!sc&!s/,<!s/4!sJ~!#EG~!#EG@I!#EG1!#@B]aO7S:@!#Doe!%pBD!%o#[!%nG<_!#mbI!#A7D!#@p[5h!#@p$:A!sg,!#>x~!#>x`1!#gH/1uQ6Nf7O2Q!#>B-!%eF%5{!#=w$S:B!#>;+!#>}%9A!sB'C!#>>+5O2S:D!#>>+5!#>>29uQ!#=x$9tfB!#>x,Q19f9f:O2S:E!#=R$:E!%e4\!#=Hv!#=66!#fV&p,2lo!#=6~!#=6B!#7nmQ!#7e@!#7C$:=!#|c$:F!s='hQ4zO!#VR&S:G!s^3!&/h2?O2S:H!s[1I!#6V&!s/+G!s/4!sJ~!#7sJS:J!%e32!%e9,3O2S:Kf2Q58O4S:Lf!sK2!&0'%5Q59O4S:Mf5!%ec+O4S:N!%`[`HQ1cQ6gO2S:OQ8p!#Re,!#52Y!#W5D:O!#Mx&:P!sVA:OQ5GQ!%b>+:QO7S:R!#U[wO!v,,1NO2S:SQ5QO3S:TQ!&$}+ZO2S:U!#V#G!sw%:UQ5TO3S:V!up$!#Wr,:W!u=w!t6%!#},'!#>\A|!tc$U!tc-X!tcxT!tcU!vH/Y!zJ{L!us,S:Z!#h^:7O6S:[O7S:\!tW~!%c]':]!#BA%!#aHZ8{!#[L$:_!sg,!#A]<!#Y:B!%eS&1XO2!wZ+!#@5-S:`!#@<a!#@60!#?|;zQ1cf4f0O3S:aQ1uQ:DQ1vf5!%kZ%S:bQ5vQ5yQ!%}w$9!#V3$:c!s3&<O2S:d!s3&>O2S:e!#?o+8O2S:fQ1yf8!'0z2!s+>S:g!#?&Q!#>|/!#>p,fx!#>d/!$=F;IO2S:hO3f:fv!#>x;!#>r/@!#>rjS:!#{ge!x=,!%ym86Af1Q:KO4S:j!#wWH9iQ8pQ!#`D'!zEM!yp2!#[n%0!$1K$:k!#[q%1!#^x$!#[n$:lQ:lO3!xV5f0!#Yr0!#{Ym:m!$CI67QO3O2S:nO=Q19Q7R!&E0$:og01bfS:pQ7RO1S:qO6!#V2>!#Yk,:1Q81O2!sn$!#VC-!#V@/!sO'4O2!#VI-S:r!#X235O4S:s!#X2,87Q8K!$&A~!$&AX6J!%y+$:t!#6++!#g~D!%t4'!$&>Qf1Q6MO2S:u!%wP$37!#yg6f0!#4E%xO2fxfv!yemQ1v!$/j%84!$0e'86O2O2!x047O4eS:v!x0-:Q8J!x0B!&Y@+!#Y}%w!$J=+!$\I+!&Y&-!sR-x!$JR':y!s/'z!$JR/!sS&!$JW3:{!$JW/!sp,!vo$5S:|!yrAf6!$J\$:}Q:yf:!s3&~!&V9>!#LW2!#{2&:HO3S;0!#L,01O2S;1!#{F$;2!#L0&;3!sl&;3!$IS/;4!#JO8!&S/+8O4S;5!#6&&;6!$2~Z!#A$86O6S;7!{~$!#E{}!&K]N!#E{-;8!#AOY:Z!#C#W!t}%!$-8+;9Q:[!tX%:!#C%]!#DYV!#t_'Q!#xI$!tc+Q!&L%`h!t]YY!v72;!#_B%S;<!#6KH!#w-%\!$G^,e!#tR&;=!uZ&o!sP$4!$Gc3DO2S;>O3!$GP'!#^ya!#^m6!#^d;uf4!&+~$!&Ew-TO2S;?f3O2S;@Q1vQ9rf4O2S;AO2S;B!#tX+5O2S;!#^F&5t!$3Y$!#^]$;D!sM,!sb$E!sM's!sM%!$Gk'!$F[$9B!$GL%;FQ1vQ26f5Q:xO2S;G!$FL'f6!vL$!#FUG!#F@<!#^85!$Et-!#:P${O2S;H!#FK&Sp,1Ff{fy!#E{'!#Et1=!#:w$i2W!$DD%!wu%W!#:^,!#;0Mi2X!sm&5!s7$X!ss-!#;G49!#;G+8!#;G7:O4eS;I!#;G,?Q8IQ!$D-+Q2EQ2D!$n?'fl!w@$O2S;Jp+01e!#@|~!#@|A!$CK-!#Q4B!&Rv,;>O3S;K!#@kV9O!#eq+!&k~%;L!#@l969!$Ks%HFO3S;M!s{$!#@mYS;!#caq!$D/f;>!#KVA!#A9%2D!$D/n!$D+~!$D+~!$D+@QO3S;O!#9a1PQ!$Ci$S;Q!{OJ!sv$;K!{I&!$D|0!$DLiJ!$DL/S;S!sA%Q;L!xW$!$DMC8!$DM'FO2!|0,4S;T!y9~!y9/:wQ:zQ:{Q!#GWBQ:}Q:yQ!#GI0Q!#GF>i!#F|%U!#Fz%V!sH&!$Dp5~!$DZ+;W!#GI&!s/+V!s/4!sJ~!#}HS!#HZ\!&rECQ!#j'/;XO7S;Y!#Hov!||%!#i_I!#ID%!$VE';ZO7S;!#}PC!#I<E!u0\!&oXP\!#Jy,\!#Jy\;!sg$]!sgZ9MQ:[O7S;^!#I:]aO7S;!#ftD!v_@K!#>N+;K!#Ho&IQ;=O3O3S;`!vxH;`Q5LQ;!$@i+!$$he!#gLE6Q!#H]+1Q1JO2!$>y&;?f1O2S;aO2S;bQ5rQ5!#G{$x!#HZ$cO2S;d!sd,3!$@L$;e!$$i,3!#4?$fQ1uQ99f8!#HT$;Cf:O2Q!#h$$!sc%7!#A4%gQ19Q;gQ26f8!#Hb%hO2S;i!#XP$;i!sF'!#HjJ!#HvU!#h2,!#Hc'f{p,1F!#Hc%!#ggC>!#9q,!#HfY!s+$!#H[5!$=}$!#b{I>!$<S5!#c$$:4!#bi+!#I;3?O4eS;j!$;r0H!$;r0AQ8GQ!$;m$;JQ!$;m1!$;K2m!#d$-!s-$VQ!$;>-E!'Kx'p!%;1$flQ;Jfkfv!#Eqe6UQ6Wf0fxfvO!&V^-!$+<~!$+<^!$%19!$%#$!#]k/4Q59O4!'1R$!$$n&!$$ie16O2S;k!$$i~!$$i,;k!#5uHk!#vV,tO2S;l!#6$'!tk+!#vU~!#vU,!#vI+yf5!&\X%Q!#u-lw!#u-6+02GfxO3f;fu!#tt~!#tt5!#tqk!#M63B!#P-I!#<I3!$V7%;mQ8pQ;m!#PGA!xg/!x4'!#tn0DO2S;nQ26f1!#tg&;oQ;o!#tg0f0fx!#K/%!vylR!#t<$;J!$vq$:pQ;JO1!#t1O=!#t1J@!#t10!#8F3AO4eS;p!#84,!%<$'!$:\~!#LA9:H!#LA,q!sM<!$;4'!#m[$r!s[-s!#KY&!s/+q!s/4!sJ~!#Lv+S;t!#LyI!#}i,5:O4S;u!$KSf\!$KS4S;v!#7zC!$Jm~!$JmCbQ:[!#9n\eQ5a!#lJ_cO7S;w!#XvH92Q8p!#4T%!%3Y+IO3S;x!#4Y$!w:'y!#IKe!$1wSQ1Y!&}'$!$bl,;z!$1o29!#j@%wf;O2S;{!s3&=O2S;|!so&6iQ19Q9C!#5z$3!#HKi!#;U@!$IA6!$I[$!%0y,!#;O??!#7Tk!%/7-8C!#j&+EO2O3S;}!#6P3FO4eg01cGS;~!#6R$O2S<0O6!s$7g01chS<1!sh/!%Ld%zQ8PO3O4S<2eQ<2g01e5S<3!sB$!t@'=Q:1O3S<4!s[&8F!s/'!%MS'!%M~&!%N8'!%O0'!%Om'!%P@+!sS+!%P}4z!#8e&!#4z6S<5O3S<6f0O4Q!uD+=Q:1Q<6O4S<7eQ<7g01fIS<!#JG$!%_a&7Q2WO2S<9!%[f6p+02!%ua+S<:O1S<;O!%f<227Q2[O2S<<Q<;O3S<=!sG6]O2S<>!%[v'!t%&S<?!|'$<@!sY56!sz$A!tg$C!sL%B!sL6dO2S<CQ6eO3S<D!sG6}O2S<EQ7!vG$F!sG575O2S<!&qq$w!t6%H!sL66O2S<IQ78O3S<J!sG69O2S<KQ7!uy$L!sG6=O2S<MQ7>O3S<NQ4\O2S<OO2S<PO2S<QO2S<RO2S<SO2S<TO2S<UO2S<VO2p+022Q<8Q<=Q<Vp+021!s4$@Q<Up+020!s4$BQ<Tf[!s1$DQ<SfK!s1$FQ<RfC!s1$HQ<Qf?!s1$JQ<Pf;!s1$LQ<Of7!s1$NQ4\f6Q1~O4!s$5!uI,!yE%!$i;'7!$i;/<:!s/'?Q!$hy1n!s-&m!$hy=<WQ81O2O1S<X!z%/<<Q!s72>!tS&<!%<,$O!%tA/!yO%!sD&|!yX$S<Y!sL4C!sL,8<!sD4E!sD-8!sD4G!t01!$j<$!sI1I!sI-x!sD4K!t,-C!sD4M!sD-6!sD&4\O2!s$5S<ZeQ<Zeg01fdQ<W!}%&a!,fU&1h2S<!|\$\g01i@S<]!wf$[Q1}Q81O4Q2aQ<\Q!s=+27!s=99Q7y!s=51MQ<Y!s=56cQ8<!s=6|Q88!s=574!%]>+!sY4DQ7x!s=537Q8C!sp6<Q86O4Q2bQ<\!#6/:^O3S<_eS<`Q<_Q<!'m=,!#5[6@!#5[,aO2S<bQ1yQ<a!$8',AO1S<cO2S<dO2S<eO2S<f!s|$!t#'!#5N'@O2S<gO2S<h!sm$g!sm'}O2S<iO2S<jO2S<k!se1EO2S<lQ1yQ2EQ!t4%mO2S<n!sM/foO2S<oQ1yfo!'1q$<pO2S<q!sK0nO2S<rQ1yfn!tJ&6DO2S<sO2S<tO2S<u!tJ07!up$vQ1yQ72Q70O2S<wO2S<x!sM1!t>$y!sM$7!sM&zO2S<{!sM1:O2S<|!sM$:Q!ug%!uq$~!#5j$=0O2S=1O2S=2O2S=3O2S=4O2S=5O2S=6Q<8Q<bQ<e!%aa2>foO3S=7O!%`s&nQ=7O3S=8eS=9Q=8!%a^AAO2S=:O3S=;!si+pQ=;O3S=<eS==Q=<!$row!#L-$!#Mz'!$<F'9[Q8kO3S=>!$<;&=!$pu&!s/]!#s18!#ry+u!#ryY9_!#J^H!#LRC!%4oD!%3TD!$qqE!'\hD!'[YZ9M!%2<$=@!#L<H!#_}$!$OD'!#Kx0!#KzmB!$p'+S=A!zRB!$oj$5O2Q!'Vl'5wf!%D>+2!%+o$=B!'Vb%=C!sL'z!%/T&9r!sB'DQ1uQ:Df:O2Q61Q!'Ue$99f@O2S=E!#6x+19f8!%-B':E!#6s&=F!$oXW!#LoO!s+$!$oL%S=G!$oO-!#4h%!#3/%!%,t'!%[8$=HQ6=O2S=I!%->%L!%->,=J!%-6/L!%W`/A!$o|NB!#MijS=KQ!#5c$!#4~%SQ1<Q<cO2S=L!$L5+<c!$L0'<!'{x'S=M!s/'N!$Kx/<c!$Ks3=O!$Ks/<d!$Ks1=P!#c`Y:~Q=!$x'E!%mRO!%E/E!%lX]9dO7S=Q!sgC!%j+D!%ht[9M!s@<SQ!%gI%=R!#YrIiQ5L!$FJ0AO1O3S=!$f\'=T!#4ni!$}yc9l!%f,43!%f,+=Uf9O2S=VO2S=WQ9<Q!%e3$!$F5+{!%dw$=X!%dw$S=Y!{|$9!$EG%4O2S=Z!$_,%7!#|]$!#4b%[!#C'$=\!#4\i!%drP!%de6+02O!%;@+B!#4,'!%de>!s+$W!#3}]!#|@64Q<8Q<kQ=5!s/$hQ<j!#4B0!#BBb!xr0!#gh;!s/I!#gp2!#g`1!$zk$!'a0'=]!$5pZ]Q;!$R;E!$vPD!$u5D!$srD!$rcD!$qoD!$qP-!#A4E!$q-&S=^!#3C-S=_!$RH~!$RH'Q2{f4!$RH';e!s3$;@O2S=`!#@g&t!#@g,5!~C%a!%1y&o!sW%cO2S=b!#@l%9O2S=!$qP$9f;O2S=!$qP$9f=O2S=e!#;a%6i!#@lHS=f!#33E!$Qw9!#@Z&!#?x-!#?n%L!#?s@!#fXxS=g!~Q=S!#Rm'=h!$e0,}!#?y+!vQ+S=i!s/'j!$ds0}!#?y4k!#?y0i!#?y2l!#3tJ=iQ!$df3!#9z8!#OA1!%a:':HO3Q!%`s+=!&/$&!s/]!#O>A!$-X:9f4!%0:/=n!#4~0o!#4~B!&/LD!#4b~!#4b+!$@C:[!#Bx=!s@;c!#4aAMQ5!+0O'yO2S=p!#4l'qO7!$c']:Z!%\H$=r!sg[]!#Q2%s!sgZ8{!%BV$=!$s1I92!#D=3G!zE$!v/'uO!#R-~!#R-%i2Y4__p!+'P$!}MF1!#wM&4!&'c1=`Q=aQ=bQ1uf9Q1uf:Q1uf;Q1vf8!xZ&v!#eL$Q;|Q!#wX$?O2S=w!s3&A!#4S$9C!#]p$=x!#D,I!#D9N!#D3;!s+$Y!%BC/<Q=H!#D<7!#8L%O!#D7,!#Q>EC!#8O,!#DExnQ=!s/%lQ<m!#8r/!$^B1!sA/=LQ=NQ=OQ!#PefQ!$[`W!$ZBJ;KQ5LQ=!$|JQB!$Z40;SQ1yQ;L!#S^2!$Yd/Q!$YH/!wttS=y!wn$qQ=3!s/$oQ<p!#I>g!wGY!'{C-!&'YIS=z!~{'uQ2{f1O2!&'R7S={f0Q1vf{Q6DO2f{fy!%$=m!vQ~!vQB!%+>,6T!$j#O:uQ6V!vG5f0Q;H!v=qO4S=|!yv$uQ=!#{K$rQ<t!vTeQ=zQ!xF%yfzQ1tO2fzfx!xF{S!#pu'=}!&Os,D!#FR+s!#FR+~!s/&>0!&Os0D!#FR3>1!#FR0s!#FR1>2!#5f]~!yo\!#?C96J!#B7A\Q5LQ!$JG6!s]F!#?j/@!#?j,!%4,T1yf0!$JE&1yf1!vv3!%412}O2f}f{!yR0!#6nt>!#6e$xQ=!$++$vQ<w!#Y-j!#;:~!#U:&!%$s';KO3S>4!#;Hc!#O}$YQ71Q;LO2S>5!#;SJ!#7W~!#7W~!${8J>4Q5LQ9!{hX9OQ1yQ>5!&\H2!vm&Q!$zh`!vg/O4S>!#}e${Q=!$42$yQ<z!#aBp!#Iw9!#TI3!&6O44~O3S>7Q8lO3S>8!#TZ&>9!sa&>9!#S|-!#SpC6!#Sp-S>:O4S>;!%]`29!+fF/><!s5/O4S>=!$J|f!$[{$]O2S>>!&/H$!%o\f!~_E!+eE'S>?!$IeG!%[FE!#Tp<!tuW!%6<&>>!&2U2>@!&\d%!#U0]!s@9;9!&\4%!#UI]!ubV!%\_$!%#T+>A!#rh%!tUZ!#sj?!%Az9=O6S>BO7O7S>C!#9AW!$O&%hQ;xO3O3S>D!uF+E!#Vuk!#t5BB!#VsI!#Vv/5O!%s919sf7O2S>F!#ta%:!s;$8!%:X$!#g_$!s+$;!&Zf$!s8->!&ZD&!%;6,AO!$'2&wQ9DO2!#W#o!#t:A!s+$Y!#t@3Q=J!$%W/!&Z/4f?!#hZ0!#W%C!#=^~!#=^H!x\9!#9R'=>!#9'%!%p3&!s/]!#f_A!#t$D!%jl[;Z!#a:AR!%&%/!%M#yTQ!&DpR!%j?,!#9>ZK!%%%$>H!#:IC!#v1e!#6X=c!#LzJ>D!#D$1!#5Zc!#vGN!%#B'2!%#B$>I!&@I0T!%8F'>JQ5rQ;aQ1vQ9Uf!,4g$!#vg%s!$8v&=Bf4O2S>K!#53$5~f7O2Q=cQ!#vH%@!/-1$yQ9D!#F+0!#5;`!#vBBI!&gq5!#drM!#vCl>L!#dc%~Q4\!s/$|Q<}!#5-}1!$ll<!s/%:FQ:HO!&Wn,>M!#4q&!s/\!#5OBo!$k8i!#G/i>?!$FGG!#ul~!#ulDZ!%5_$>N!#EK]cO7S>O!sgZ8{!#u@$>P!sg+!$+$0O!#s1t!#Bz>!$k>+4!#Bw2:Df6O2S>Q!$kH+;{Q;|Q=w!#B?&C!$E7~!$E7-!$'R1!$DC%!#r1,!$k1&?!$'\MA!#4?j!#4$;=hQ=jQ=kQ!$&Bs!#BH'9\!#BH%R!#3A&!s/\!#BH~!#BH%!~:~;7!}k<!$%B?!#e8BGQ!$$u'!$$rcc!#RL_f!sd\8{Q!,/L/!$$+2!#AWkB!#P#K!#A?$!%B]$2O2Q>K!#A?-3O2Q;AO2Q1uf7!$E_&f9Q1vf3!+}_%O2O2Q=dQ=e!$8l%!,gH%6i!$4Q0!#AJs!s+$!$#Z?!#4G5!#A_N!$Dr}S>SO4!$ng5Q!$bH,g01i`S>T!$ne%8!$ne0a!s/'gQ!$ne1o!s-&n!$ne=>UQ7qO2S>V!ws%>VQ<d!#Ts&!$cq'>TQ>UQ7rO2S>W!sO&W!xD$!sO9sO2S>X!sO&X!sx>tO2S>Y!sO&YQ37!sO;uO2S>!-\y%>ZQ<s!sO;vO2S>[!sO&[Q70!sO;wO2S>\!sO&\!sO=8BO2S>]!sO&]!ul'!$o%4S>^eQ>^eg01jjQ>UQ!$nx%oQ1cO2S>_Q<]!s4%Q7qQ<d!$la$!s=0rQ<i!s=6s!sT9tQ37O4S>`!s@4uQ<s!sW6vQ70!s=6w!s=88B!t[&bQ>_O1S>a!#:#2S>bO2S>ceQ>cQ1~Q4\eQ4\eg01l9!zj&9!&`f8=:!&`f9A!&`f4p!{4+!{+<Q>aO2S>deS>eQ>dQ<8g01mHS>f!%#&%A!t]&:Q!'XGB!-}F+S>g!tl3B!tl5q!tt+!|r>hQ<]g01nVS>i!,>G$obS>jQ!'Sn$1!'z&$!/f\$>kO3S>lQ2dO4S>mO4S>nQ1uQ!uA-!su$Q!sp$Q>j!'T-%1<O3S>o!s^&pO4S>q!s^B>Q1CQ!t>%r!s^&sO4S>t!s^B=!t>,u!s^&vO4S>w!s^?uQ5!uC$xO4S>y!$p/$>zO2S>{O2S>|O2S>}Q<8!}1&!/bd$>g!/ac$>~!%P[$2S?!#{0$9Q>~Q>kO!$q{%?1!$pQ2@fqO3S?!~0$!$of%?2O3S?3eS?4Q?3!$pQACO2S?5O3S?6!si+rQ?6O3S?7eS?8Q?7!$IV&=O2S?9!$IV,!#Ub%1w!u4%?:!#:u$S?;!s/'<!$IY0=!$&,3?=!$&,/!sn%>!#;e,5S??!#SZFg020nS?@!{S8LO2S?A!{V'?B!t6$!tA&?BO2Q?>!tO':!sg8N!|<,?C!sd$!#=~0!#Gr%4qQ8Zf8Q4pO1Q4Yf;!&1%$?DQ?;!#?y>!#H$1!&V'1!$se/j!}/&4|O2S?E!s[&!s/]!$KLG!&To,!#ux$7O4O!%RgD!#UsU!%xH-!'J]'!s5%>>!#vG&aO2S?F!&z|%S?GO3S?H!#VBJ!#oRE!$-V-!/nQ&O3S?I!t24]O8S?JO!&1rZ!t[F?F!#pn&?K!#wii!#Ly}!uGF>!%y{&S?L!#K^G!$MqD!$MRD!$M3J!&#_1!%X[%CO2S?MO3S?N!u2+O!#Y12!$jV~!$jVD!#9D+9f1!&~T-!#uN%<!#CA$Q?>Q6N!#7D&P!#4k%!#uX$!%F%'!sr$f9O2S?Qf<O2Q62Q!,O&$60!&h~$!t;&f9!v:&R!#Z+W!#LpB!&hoS!$wy'R!$wy+!s5&2lo!%[:0!#879R!#87,SQ1>O2f5p+02G!#M]N!&iH%i2Z!&1o%!xw%Z!#M2,!#MJ$!#MhX!sn%!#Mn&?Tg021_S?U!#?,'?V!/13&cQ1>Q1wO3S?WO1S?X!s<'!uq'?5!ue+Y!s<$6!sX$:Q?Y!sr&ZO2Q4c!s6'!%K[+S?[g022@S?\!sS,]Q?:!#Jv+4!#EQ8DO2S?^!tF+!/{o%?`!#?4$?`!#<N/S?ag022gS?bQ!sQ+cQ1y!uP&2S?!%oK$!s7$!t@:EO2S?e!t@+f!sm&g!{2%?g!%Z{$!t@+hg023NS?iQ!sQ+jQ?W!vZ'!yP9!-1++S?k!#?G%w!vK,lg0244S?mQ!sD&S?n!sz,!u-:G!sz-o!s\&pQ?o!s},q!wr$!sB'r!sr>HO2S?s!su+t!sY&uQ1cQ?UQ!0$>&?vQ!y<,_!y%-`!xv%!sN+w!xy/xQ?\!sA,y!xt0?!-b1%?w!xG2zQ?b!s[,{Q!x7/!s[%v!s[$!wb0|Q?i!s[,}!w]-`!w60~Q?m!sN+@0!sN,?wQ1_!sN+@1!s_$!s=%cQ?Up!01@'@2!v$+!s;%!v%+K!v%$!sP-3!v&-@4Q?\!sB-5!v'0@3!v'%@3!v'1@6Q?b!s\-7!v+0!s\%v!s\$!v+/@8Q?i!s\-9!v,-K!v,/@:Q?m!sO-;!sO,@3p,1F!sP,<!sa$c!t:$!v/&!#5_$S@=!v//S!v/-?!v/'!sP'>!v//?!v/%!sB'@!v/1!-IS%@>!v/2A!v/%!s\'B!v/1!#I6%@>!v/2C!v/%!s\'D!v/-?!v/0E!v/%!sO'F!v/->p!&^'%!sP%G!sa$c!t:$cf5Q4OQ4nQ!-&v%!u%$Q?:eS@HO1S@IQ1!/W_+!sD%S@Jf=Q!sE%KQ1uQ!&ei'!sE&LfE!sE&M!#<m+@!v5$f@!sL+NfM!sL&O!sL,!-;x$fH!sL+!'|=3`p+01RO3S@!-2J'p+01QQ@QO3S@ReS@SQ@R!#P5AcO2O3S@T!si/SQ@TO3S@UeS@VQ@UQ?9Q?<Q?=Q??!$`n/=}Q>0Q>1Q!$R:1!#nbK!#fOA1!#MZ=uQ1cQ7\O2S@W!#{x&>!$Df&!'{3%Q!'z]'8j!$D{&!'{5$1!+RX$2!&83$@XO3O3S@Y!#NA-@Z!tB&@Z!$E3=!$Df68!$DW+f8!s='5Q1cf7O2S@[f8!s5&8O2S@\!#d]$S@!%$>[!#FvE!#Mu$@O2S@!$A~'@_!#y-$@!'R|D!s=8g024ZS@a!tcU?IQ8pQ5!#Lo&O6S@b!#I=H?H!%gU2?IQ5\O3Q@^O3S@c!$0{'S@d!#P@_!'9B'!#QF$!%lm-@e!#Nid!x:;i!xTY!#SN'!'S'3@f!$sL$@g!$GWx!$Dc$!t$[!$GW;>!&`|;>O6S@h!tC^!&]d<!'|o<?O6S@i!$^FM!#Pw0>kO2!w_%!$8]'S@j!#Pk$S@k!#Pxhi2[4__x7!s4$[i2\4__x!s`%\!#Q<AB!$G]L!s%%!#:E&7O2S@l!#4w$mQ?Wg025>S@n!#<Q&o!#K]+19f3!#Qv-6!%<R-@p!#?['f!s6$qf9O2S@r!#=D+!#Lf'Y!%=5&!%qH'@tQ9qQ1uf!%h~$v!,yr&f!#=[$1uQ9w!u&'9f8!&^8$@u!&Lk$@!sJ:JO2S@v!sJ%B!sJ:!un$!-Ey$S@xfD!sM%!sD&!#f\'!u8%!s+P!#SBH[!s+$\!#SN@!s+$!$Iy51yf[!#AZ%yf[p+034!$J,,!#S\1f\fBfafg!$J-@!,gQ$C!#R`^i2]!#Sa%!'}Q$]i2^!s7&!'}Q$^i2_!s7%4!&W/$_i2`!s7&!'~=$`i2a!s7&!&,C$a!s+$!#S]%!s+$Ji2b2H!|p%bi2c3H1!$gW$ci2d3H!,{9%di2e2r!sj%ei2f2q!s2%fi2g3H2!t<%gi2h3H!,|F%hi2i3H!,{g%i!sk'j3H!,|D%ji2k2r!s_%ki2l2q!s2%li2m3H!,|z%mi2n3H1!&aJ$ni2o3H1!'q%$o!tr'p3H1!s`%pi2q2r!tL%qi2r2q!s2%ri2s2H!tW%si2t2H!uJ%ti2u2H!t\%u!s+$bi2v2H!t/%v!s+$0i2w1q!s1$wi2x2H!v:%xi2y2H!uy%yi2z2H!tQ%z!s+$J!s+$K!#~6%!#]K&9GQ>hQ8!~1$z!#oi%!|/%Q@z!|0,O2S@{eg025[S@|Q>hQ>lO2S@}eQ2Op-0g026fS@~!#qB&mO3g027CSA0!#qc,g028MSA1!sL-SA2O4Q!sy%A2O2!+Sq,101SA3eQ>neQ<8Q>qQ>|!&B4%>g!#5;%2{!t{&?YQ1<!t{+pB012VSA4!#rM+>gO2SA5!sU&>g!sU,SA6Q!#qg$!#q&%!$uxXAQ!%Wq0!#^Q'N!#^Q,!%J?-N!$G8++02C!#]}N!%WIlA7!ure!#:3D!%Ux~!%Ux7!%UY~!%UY+!%TvJ!#G5%i!#pD$A8!#?N0A9!#iA~!#iAN!%Tq$!%TL'=Y!|<&=[!|<$SA:!|?&;!#;lo!%Soa!|V,f!$^MA!$CCkO4!#3K&wO2SA<Q:pQ>gO1SA=O6!#6^61O2SA!#Y$&!vt&A>!#4a-SA?e!#5^%>oO2SA@!#6Y%Q!#6T+pO3Q!#6O/Q!#6J+pO3SAA!#6J+A!#6J4BeQ>q!#6J$tQ>{!$%A21!&s}&q!&s}&A!#|_$SAD!$%S&AE!u3'D!$%S,AF!#3K/!#W4-!#3W-!#~a%!t2$w!t2+G!t2&H!t[&AG!#~T5!sZ$y!sZ&!#]E/!#ET%AI!#4^%!&h@R?DQ4Yf>!#~m$AJ!#~m1!|03!#X31:H!#Wn250!#~g1AK!s[39X!#Xq&yQ50!sP+!t&E9XQ;1!t&-!sX&!t0+!t95!sj0!+U7$?O2SAL!tn-!$V=&!s/,K!$$&4SAN!$$,1!'U?E!#U'U!#xT/!s+$:SQ;>O3!#VK%:OQ;=O3SAOO3SAP!#~T2!#~O]:P!$W1~!$W1Q!$VjD!$VKD!$V+,!#{y4!#9\4SAQ!#9_K!$V/R!#{h,2!&th$26f4!&cI$AR!~1$!#{X+!$V9<!#O9$CO2SAS!$VC~!$VC-SAT!%tN/vp!,pH$D!,1l$E!#zy7EQ26!sN%!#4_,f<p+01C!$VeISAU!#:K,^!s+$Z!#:,,!$IN^!sn%]!t$-!$W:&?UQ!#8B'VQ!#zR/EQ26fr!#7\'WQ!#zQ-AW!s[&X!#tY$!s6&!#nI,AYQ?\!sN,Z!#zL6!t1$s!t1+!#R[%A!$G#%A\!#8F/SA]Q?bQ!sL+^Q!#z+5!sx$t!sx+!#tB%A`!#<r$A`!#o%0AaQ?iQ!sL+b!#yo3!su$u!su+c!sO$!#oB-AdQ?mQ!s?&SAe!#y]3!sh$v!sh+!#{&%AgQAf!sk,h!vq$!sB'i!se&!#;o'jQ1cQ?vQ?xQ?yQ?zQ?{Q?|Q?}Q?~Q@0Q!#vW1@2Q@4Q@5Q@6Q@7Q@8Q@9Q@:Q@;Q!#sx1@=Q@?Q@@Q@AQ@BQ@CQ@DQ@EQ@FQ!#qA0Q@IQ@JQ@KQ@LQ@MQ@NQ@OQ@PQ!#o7$!#nRv!#=m-!#n^<!#4$3!#nU4!-us&!'li'!$=:';1Q@XO3SAk!#=V/l!#;]&l!#m|=!'jF;6Q59O4f6!s=56!$SL%!#mjX@_!&TsH!s=9!#l<JAPQ8pQ!#k{-Am!#<NY5cQ:Q!#<NEX!#=VZ!%2S?!+i;$An!t'[!#i}?!+hf$Ao!t'C!+fX,!#h&&!#O\~!#O\J>QQ!#g,14!&fs$ApQ26f6!#=>%qO2SArQ19Q@qf7!#8%+!$_K'6!'d#%Q5yQ!%0Q-!#gg$As!s;->!#fw$SAt!s;,!#el$7!+R2,!#fw%!s>&!#f+X!#Q8m1vQ1wp+01fO2SAuQ1yf]!#79%vf]!s?$!#ei0^fDfcp+01d!#>+'!#Zf=!#=bj_!s+$`!s+$ai2{!#e@%!#aY${i2|!s7&!#b/$|!s+$!#eQ/!s+$b!s+$!-a&$d!s+$e!s+$!-ld$g!s+$!-bZ$i!sJ-j!s+$k!s+$l!s+$m!s+$!-PT$o!sz-!-mB$!#cJ$r!s+$s!s+$!-mK$!#d#%!s+$!#cy%!s+$w!s+$x!s+$y!s+$!#cbE!wh$w!#cb0Aw!#cb/Ax!#T&'rO2SAy!#T&4s!#T&=sO3SAz!#T&+z!#T&4{eQ>t!#T&$wQ>z!#cN%AC!}'$!#cN,AW!#Uk0|!}|$VSA!$Vx,ACO2SA~!sX'C!#cQ,B0!#`]A!'<?`!$sX;!#Rd5k!#<2+B1!sP<AL!$'h$B!'\s'B!'\s&!s/,1!s/4!sJ8!&GUB!';PC!%4%D!'9>f!'7{D!'x#[9M!%$:$B4!tSD!&l,I!'#n%!'6e&SB5!#PWCB!s/%!%5@l!-cI$4O2Q;bQ;dQ;fQ!&'r$;Cf;!%r|%!|#$;iO2SB7!#8oi!#Ot6B8!#Ot4A!#Ot$!#8I%S!s9$p,1F!-r2=!#8S/?SB!#re$!$qt-!#OLd!#lP&B:!~q~!~q5!'gR,!'EQ[;7Q;X!#DZD!|yF:!|W^!tj:P!'cbI!'bRJ!''G%`!#m3$B;!#m30B<!#DSa!|wQf4Q6PO2Q;BQ!'a/-!,TA&vQ;e!'a+-!'`r$1!+W;&5!#Z{$Aq!$+f%!#C5H!}8P!#Bo7A!}5>!'`s<!|:-!||n=!#m2$AC!#m2$B>Q:pQACO1SB?!#m28=O2SB@!sU&A!#@1'B@!#>H/BB!#@1'uO2SBC!#@14v!#@1=vO3SBD!#@1'BD!#@13BEeQ>w!#@1$yQ4\!#@12A|Q1uQ4[Q!/2H%28jSBF!t<&BQ22!1#G$29jQ1YQ1<!#YR$1SBGO4Q5m!,a,$!z?$VSBHQ!&fG$A~QB0O2SBI!t'/Q!s~+AQ22!v\$!'14$5mO3SBJO2SBK!#5+~!#@t@!%c;'xO3SBLQ:;!#@J'M!sS<@WO3SBN!s='hQB2!#AW,O!s^3BN!+U=,BP!#@t&M!s/4!sA+O!sA3!sr,LQ!'x2+BQ!sW4P!sW6!tu+!#CN,!sM<!#m}+hQ4{O!#n`3!ts6Q!#C5+SBR!#C:2O!#CHZ!'V~D!#CH~!#CH+!#WKV;7!%aIw;!#o?$!t$\!'w3<;;!#;Q3!sO9B5QB<!%S#DSB!#6b$!#:oN!}g86Q!#DX+!#W0-8!#Oh$!&V3,9o!#:m$!/:{'!$>>$@x!+kv+B7!#77%;i!$3%0!#E;tSBT!#:~,!#E$\>SB!#mT-!#;&qQ<8Q4[QBJ!$5Le!%w=2!'oASGQ8u!#xT&!#AU9Q4[!,4BmBVg02:JSBW!#:A'ACQ2?QB:QB=!v1/g02;_g02<JSBX!,ZA'!'0u$!/{-'!$0#$BYg02<dSBZ!%4H%BXg02=ISB[Q1vg02=i!sg+!s_'!,>J%!+42'2?Q1<!s<'!s{$\O<!w]~!w]<8q!w]IBY!w]'SB]!w`Y!,3p%!wb+^Q1g!~8&AWg02>KSB_Q1ff0O2SB!$ne%B`!#Y_%B[!1<V$BaO2!~1$+01cf!%0w3BfsO3SBbO!%04+BbO3SBceQBc!$_e6?eO3SBd!sW+tQBdO3SBeeQBeg02?5!ts'cQ!tn%3O2SBfO2SBg!tq$f!tq$cQBaO2SBhO2SBi!#4=%!sG1!$Mu$O2SBjg02?\QBgQBi!sL4cf!%1,$3Q1<O1SBkO2SBlO2g02@E!sZ$gQ4Op-0QBg!u,$!s1%QBgO3eO3QBZ!#6\&y!ss0y!s=%g02@k!/?5$0O2O1i2}1y!sJ$}!sP&BfQBf!vJ&BfO2QBhQBlg02AI!#7a/!s%&9!t40!s199!sS&!s{$g02Ao!t[+BRQ19!t[&4O2i2~1m!s]$~i301npB0130QAcQA!x-'Ac!wt'!s=%O3eQBaQBkg02C6!}L&!s%%B[QB[!tc;o!uZ'[f0O!,oN&3!}S&B\O<OBO<O6f2O4QBj!#F6~!s%$!#C814~Q;U!#D8'm!sE4!#us&;!/kb%Bn!sS+o!#C@&!s/+m!s/4!sJ~!#`l:!#DZ;!#vn$;5!#w>':Mf3!&'g-!$ecw!#Tz$KQAOO3SBpQ!+[nL5IQ5L!sg&Bp!'LH-!#v3ER!#Ft~!#FtL!#c>D!#bwP!wHW\!w:T;!+f>&!''V}!}V;!#uN&Q;nQARO2SBq!'P[$yf1Q19QBq!#80'Q:b!%WR%>I!'rd't!,I/%5rQ9pQ5|!%Wv-!+tW+!%rP$!+\$%@!%27&!tJ$!/Z2$Q1yf9Q@v!#FWS!#F]B!'Q5A+01D!#Fe'!#;Q%A!+,A$f=p+01B!#FoH!'ee-!#Flei313Hx0pB21!,[x%!$I-&2i322HxpB013!#8&%SBrO8O4O4QB>Q!#[&&BB!#Wv=BAO1Q!#Xe/SBse!#ZY1>uO4SBt!#[+4x!#[+=xO3SBu!#[++u!#[+4veQ>ye!%Z,/g02C[!sw/!%U+$!sz$O2SBwQ>mQ2aQBwQ>p!s/'s!s/'v!s/'xQ2bQBw!$C}/BxO4SByeQByQ7LQ!2,V$<[Q1cO2SBzQ1oO2SB{QB{Q1nQ!s7$p-0f0!sM+p-0f1g02DjSB|!-0N%<]Q1gQ!-B8'!'Kc'@!%RY/?tQ!%R:1H!%R:4w!s-&v!%R:<f1O2!#@d$f!#?3$331si341kn200112}000121133134i351a!s?%35!s?&2}130!yI$5SB}Q<]!u_%Q<]!uZ%!%S'$O4!'y>+SB~!vt${!sS71Q1wO4Q2?O4SC0!sN=>!s{3C1!sS==!s{/2!sN&C2!xA${O1SC3O3SC4O3SC5O3SC6O3SC7g02F5SC8!w_&1DQ1EQ19Q?Z!$BF$C9!#K}'B[!tX+1SC:p+02I!#Ab%C:O2SC;!#HF2AfrO3SC<!#Gm'qQC<O3SC=eSC>QC=!#HI7^O3SC!/a<+sQC?O3SC@eSCAQC!/a?H!#Lmfq!#LmB!#Oj-!#O'&!#M#&i366__sat!sY$36i37!s6%2!s6$7i38!s6%3!s6$8i39!s6%4!s6$9i3:!s6%5!s6$:!sl%!#4x-SCB!#9y&!%243!{X'SCCO3SCDQ!/Ti-!$1/$CE!sd/Q!%9l':h!$rO&CFQ!se%GQCE!xI3IfzO3SCH!wm+yQCHO3SCIeSCJQCI!xI8AO3SCK!sZ+{QCKO3SCLeSCMQCL!$V6;!xU;8_!%TKG1!#Gv=!%,{$]O2SC!#fY&!%-+'!#Gt+r!#g329XO3SCO!s=34yO3!$?&$CP!#4<,!#eR6!tH&^O2SCQ!sn'!'qd&@WO3SCR!#Ik+!#e}2!&zy&8hO3!s:&9[!tH&S!tH4!&MOA!s+05Q1cf:O2f:!%/J,!s2/!&Mz&@[!s=/!04r,>:f3!sJ'\f5!sy&9O2!%/m%CT!%/m~Q1cQ1PO2SC!+>lHCUQ5LQ?!/kl,C!'>}D!%#?E!s+%WQ95O3Q?G!%,x$!%/=2IO3QCUO3SC!,]h'C!$A6Z@_!tfA@^!u_4Y!u_aW!$DJ/SC!'uFC@!,YzZ?KQ8~!#iw[?L!vR<fQ>BO7SC!'vK]bQ@h!sd]eQ@i!#lH_!%/48@O6SC\!#lGD!xO@?N!$_r,IQ?MO3SC]!x]+^!{nGC]!-,H$C_!sr,?N!%Z<&EO2!#S+,SC`!#N~2O!$GAf[!s+$\i3;4__x!sX$3;i3<5__x1!#C^$!&$'B!#9ZO1uQ?Q!#NP$!#<\&a!#<V%!%/l$@qf:O2O3SCbQ1uQ1xQ1yf:!sS+!,,1&5!#=g+3O2SCdf;!s\%e!#=L&Y!,[@$!&6A01vQ1wf<O2!&$k$!s7';O2SCf!#Qg'f;f<!'H%%!&Qv&!$+[&!sP$gfC!s:%CgfE!s0+G!sx,9f:!#DR%h!su$!s3&iO!$%6&Ci!#iS,19QCh!x_%!#QYX!#QeN!%0J33!sJ$3!&&|A!&&v/!,]9&W!$}S+f>fB!s90!%0T5?fCf<f=f@fAf!&9%&!$t97I!#DW&=!#Co$9pB213=i3>!s6%!{K$3>!#DM$!#DC$!#D923>i3?!sT%!sH%?!sj%!#DU-!%qh'!s+%12V!s+%Q?rQ?pQ?U!%W$$!#Cf2EfvO3SCj!#C2'uQCjO3SCkeSClQCk!#Cf7sO3SCm!sZ+wQCmO3SCneSCoQCn!#CfX!#ICC@b!#Hq;@o!#s?-!v>&!vZ%7!vxA!sV%SCp!vk/SCqO3SCrQ?\!vU&!v&%!uT~!#A'D!#=j,!u~<?:!u~cs!u~1tO3SCuO4!yu<1?Q@>!%W%+Q!#OV$!#O$$!vs3!z%$w!%Vh+!sS1!tH2xO3SCyO4O:Q!#VNC;!#VN0Y!#VN2C!#VN4r!s-&q!&%b=Cz!,e88O2SC{eQ!s&'7LQB{QB}QC0QC6!$6L%?YQ1c!u08f0!$5;%!$5{'C|Q!#TH&!v8%8!u:$?QBap+02J!#nh&aO2SC}!vT0!z>G!#wZ$!xuG!wD,~!t4S!#<$D!#M-$!&RB:8hQ!-'2/!sUB;rQ4y!sU0!#Lj;!+>E$!#Kx,9O4O4SD0!#KdC!#V;?oQ!%Nf%W!&R@Q!-$QE!#CJ9!,|e;>@!&PG$D1!tMF!,aUe!,{$D!,yyB!%51%!,yy,D2!#D:o!%53`9nQ1uQ9mQ=V!&D6-;C!#BI+f6Q=[!#A:$A:Q9A!#@}M!$c1e!#@M,=J!%5C7!'o>+!&Qm'!%5AB!#3%NO:Q!%B'%wO2SD3Q:pQ?YO1SD4O6!#7X>Cz!,C53O2SD5eQ!s&'!#6N+1QC5!#5q'Q1LQ1MQ19QAXQ1CO2!#c8'!#c'$GQC;Q!#^k3!#]s$Q!#^E5EQ26fx!$}O&!sL'!#]k$!#]=F!$tW9Q8^Q:y!'7W+!#]O,!z&61!#5q,!#}t4!#[W::=Q9XO3Q!#\k+!#\i7!%d}+!,cD-!#\3$XQ!#\-+!#\+T@\!%dI2!#[}-!s2+!$v$84Q56O4!#\&'!s='5Q@[!$v$H!#ZWnP!%3;$AO!#7l$!#Z>'!t0C!#YJb!$vn0!srC!#~vD!#7}f!,r5-!#7}8!#UbB!#UT8M!#UT/!#UMz!#8E5!#TvDuQ@lQ1yf7!#TC%!$2x&!$uU&8O2O3Q@L!#LX%6Q19QCdf9!s=$!#UV%vf9!'Ds$D6!#8k$60f=O2SD7!s3&?O2SD8!s3&A!#S`'ASQ?R!#SL'?R!#SL0AS!vW%2!%\d~!%\d:!#9Y,fAfEp!0V}%!#R^,BfFf?f@fCfDp+01Hp!'#89i3@!$t5$!%X4$3@!s+$=!#9e,!#KYA!sV%i3A!sm&!#~'$A!ss,!#R`CAiQAgQ?U!%08$QCqO3Q?\!s4'tO3!#LM>KQ@3!&#Y+QCv!sc$!s5+xO3!#KiBCz!+sI8O2SD9eQ!s&'!#;<+2QC4!$Z2&WQ!#J;0FQ1JQAW!#J;+HQC}Q!#H}C!#:JE!|;9!#HT:9X!#HxEy!#Hm@!$U;g!,%,C!,$fD!,$Ga!$47$!,$-I!$ft$!$475!$fqe!x/86QQ1uQ;E!$3O$!#a0&2!,I+$!#FR%9!#FR'!$cX$pQ;GO2SD:!#4K'D!&X2$Q5s!#4>A!$R^If!+]04Sf~p,1Ff|!#3P3;pB!#Wx1!#3,$!#WxGp!#F23AWQ!+m;&AWO1!#F+D=!#F+4;eQ!s&&SD<!}q13QD<Q;~!s8%O2!+]'$SD=!+]2$2GFSD>!t=&Cz!$'E%B~QC7O3SD?O3SD@eQD@Q4OQ1m!$'Y$DAQD?O2SDBQ1zQDAg02HRSDCQ2<g02I_SDDQ7oQ5mQ2aQ2OQ2d!s/[bQ2O!$BY2SD!#Y&$hQ<[O1g02K;SDF!+O@'1SDG!sF-QDFQ84O1!s90!sG4@O1Q2b!s9'!t@,SDHg02LFSDIQ2LQ<^Q>bg02MXSD!,%U$!#[#$_Q!#[#1D!#[#4s!s-&r!#[#/O2QBxO5SDKO7Q!w5%LdQDLg02N8SDMp,2fxQ2<Q!vq%DEQDH!tU%QBxp!+s<$!tR%f!tR3E!tR5t!tZ+!tR/SDNQ7T!#\T$Q2LQ1|Q1f!s/$!36~$fQ2L!36~$DO!uS$Q2Ng02OISDPQ7|Q2QO1SDQQ2aQ<[Q7[!$Vm%!s4+!$13&!s9-?!s4/3!sB032!s4+8;Q81Q8DO2SDR!s:-@!x[$!#@'%1O2SDS!sf-!tK03!t804v!s4+!sw,=!s/'E!s/'8!sX'!/7L%!s4&x!sF'C!s/'6!t%,7c!t7/7d!s4+<Y!s=-f!sK0g!s40h!un,<!s=-j!sK0k!s40l!s40m!s40n!s40o!s40pO!{U$!{R$3!s$aSDTQ2ag02PXSDUg02Qd!/7T+DS!&iZ$DUO1O3SDVQ2=Q8BO1SDWQ!&jH2q!xA$2!s%~!s%TWO1!s$~1SDXO1SDY!&nk711Q1UO1SDZ!&ns7!s\-!&nb71t!&nb7!w%%DX!tM%[!&no7!s=78BQ!tW72>!sT8!#XW&!sB8?!s=83!sT932!s=9<!s=9=!s=9!tt93!tX94v!s=9!v797\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=%!&w44!s$cSD\!t;$iQ>l!s/'o!s/'r!s/'u!s/-bQ>i!#63$]!sk,^Q2b!$M7%>iO2O1SD_QD]Q2aQ1nQB{Q<[O2SD`Q<]!s4%QC2Q8@!u`%!s=01!+j$0!sB00Q84!s=5B~!sY/bQD`!#A]-aO9SDbQ<6!#Dy%4OQ1ng02S0SDcQ1m!+yN$2SDdQ<]Q!s9,Q!s[$O4SDe!#X;$Ddg02T?SDf!#A++5m!#A/%!#Bd,Q!#B_$DN!#Ax'gQ!+z]&8QDeO3dQ5ng02UFSDhQ1df0O1Q1df1O!,\Y$zQ1df2O1f1!1X0$zQ1cQB_f3f2O2!s/%!-\8$D!+>;%!sI,2f1!sI%!$N]$!sc%df3O1!sA$!%^M&DjQDi!sB&4O1!t$$!sB&g02Udf2!tJ%f0n20!$S3&12!s-%0i3B2b2pB013Bi3C2b1!s2$C!s+$0SDkQ!uM4DjpB113B!s+$C!s+$0SDlf!#CJ$MQ22Q2LO1SD!-/0'L!#\P'B_!sK%!uO$Q1fQDmO2O3d!$oO%KSDn!3X<+Q:7QDAQD?!s+$!#J]&!#{B$>!#{B0!/Vp&!#Em'F!#Em4u!s-&t!#{B=Dof0O3i3D1l!ux$DSDpf1QDC!y=7gO7f0O6ON!/^Q+1ug02VHSDqQDog02WSSDrQDbO1SDs!xp%uQ!3I~&Q!3Iy$2X]SDtg02YkQ<^g02[9O2SDuQD!'/H$!#G:$v!v`$gQ1{!y/%SDw!+|~%@!yX'!+7F+120!tY%\BSDy!$XI%EQDoQDbO4!/`;:>Q!#HH$EQ2NO5SDz!/`>'0!+wg%!uJ$]LSD{!uJ&|O2O1g02^TSD}QD!&bq$g02_aSD~!sJ%E0O!/m^$!1h{&pB!/]q$!vT/QDq!xG&?!xG1o!xG3G!xG5v!xO+!xG=E1Q!wG0!vn+!ve+A!ve&E2!ve2Q!v`+FQE1!v`@?!/cu%F!v`%E3!v`4E1Q!vS%QD}QE1!s|&!vA9!/e@OA!tI&H!tI&4!/eC-R!/e&%SE!/e,7HQ!/e,1x!tU$!/e,,!-2',O!/e,TI!sd,SE6O!/e,,E!1pJ&!sk%\Q!s72!/e,,E!+~x&!/e,7C!{z$E8!#5Q&!x+%!vl%O2O2SE9O!/e340!z<3A!z<0CF!z<3I!z<5x!s-&w!z<?:!z<=E8O3SE;!z3<HQE:!z35!xN-!yq+:!yq/:!sb&!yq3!ue0B!'5cCJ!wt+!v%3J!v%5y!v1+!v%><QDsf1!v%5!x9+D!}?'=!v2<IQE<!}?@B!{t&I!{]&>!{t/!vL%<!vL/!s|'!vL1!}7PE!tA&!3Oh$SE?Q!|{9!3O&2f|!|{3{!|{`!3N^-E@!|{0A!|{3A!|{<@!|{?G!|{%B!|{=C!|{8!z6+D!#830B!yr3L!yr5{!s-&z!yr?DQDsf3!yr51{f6f1O2QEBO3SEE!yo<L!to&E!|#DM!|#<M!u35|!u;+!u3>F!~D6?!zv+4!zv'F!zv/!$-r$!zv4!uu57!$vu$!x,$H!|o'G!u~<M!u~&F!wo1C!ub3N!ub5}!uj+!ub>H!}t@F!|Y&M!|Y&I!u|+5!u|'H!u|/H!sS%!u|0!}rPI!t?&!3Tz$SEJ!}r:!3T<2!%Sc%!}u0p+01@!}x`!3Sv-E!1~~/E!1~~2E!1~~;EK!}x?!3Sy?SEM!}u8!yi29!yi-!0vq%SEN!yi<P!yi&I!|iDQ!|i<Q!z,4!%b?$!s1+@!z3?O!|o6J!yq+8!yq'O!yq/!u%$P!yq2!uM/Q!uM&J!|81S!u13R!u18B!u</!u1>P!|>@J!z}&Q!z}&Q!uK+!,Et&EP!uK/P!sS%!uK-!|<PM!t=&T!t=&R!|<:T!|<6E!|<6D!|<`U!|</S!|<0T!|<3T!|<<S!|<?O!|<AU!#;38!y8'S!y8&L!{_DT!{_<T!yT8D!s1,C!yT?V!{_6R!y:+<!y:&!tt%M!ttDU!tt<U!tt8!u#0!tt>W!za/W!yW%!za0!zL9N!zL&!3Ul$SEX!uO+=!xN$QO1SEY!zQ&!3U3&1!&?+,F!&?+'w!zY4E!zY1SEZ!t\&SE[!%@c'!vv0!tM2!vv+N!vvDV!vv<V!vv8F!w%/!vv>\QDQ!vv+\!u|%DVO3SE]!vyBO!vy&V!vy&^!uR+>Q!vq+V!vq6G!&<p&E_!$Fh$E`!vw2!0wQ/SEaO3SEb!t]&!|v%ef0O1QE[g02`jSEcQ1cQE`!u{$!t|9!0z&%2!0z&$SEd!t|+?!t|,W!$VI'!t[-G!xT3e!tX+012Vf0QE_Q:pQE_O1SEfO6!xa1!v5=E_O1Q!uS%g!w2'DkQ!#^k'RQEY!#^c&!'-C'!#^c&R!#^c'EY!#^c/!#<q&!#|/$Q!#|/,QO2dO3QEYO3Q:7Q1gQEYQ1g!vP;R!vP&!3Op$SEh!u?+A!#7k'!3O-/p+01J!xJ+iO1SEj!vh0I!xE1kO3SEl!up&i3E1bpB013ESEm!#W=%!vj2!tk-Q!tk&X!tk&n!tk+@Q2R!tl&X!tl3I!tl&!xP+6!2s%$E!0R&$O4g02aFSEp!#;5L!0xG%2!0xG$SEq!#;59[!#;55LO!#;54K!#;5_!0wa-E!1$4/E!1$42E!1$4;E!1$4>2!0wa?SEt!#;52fAQEp!veDS!ve&!#6@$SEu!x>+B!#]7+!vv7Z!vv6K!vv6!0{Y7!1_$PB!1_$1BQ2WO2!wT>[!wT/!0tF/E!0t5/!sr%[O2Q!s>7!1]b&!wb%!0tT61{fD!#H=,U!whAx!wh'QElQ<8!#4\0!~C-Q2RQ!}U+!w?+!s9$!~Z5!w@&J!t1%yO1SEzQEkO3O3SE{!w2UAO9SE|!v%0A!w5C!3Zo-E}!w50~!vu2A!w5&!s>6!w51}!w59C!w5-!3[-;SF0O2SF1O2SF2f0Q<8QE{QF1g02a`SF3Q9}Q1k!vl+EjO2!s3,zO2QEkQEkQF3Q1g!sR%!t2%SF4!sN'O1!s0-EjQEzQ4OQ1gQF!#;n%!sE,O2!sp$c!~'$!uY$EiQEy!#9W%1!-2B%Q2!u/$5!$u&2X!xL%3SF!'if'!#6O$F6O3SF7eQF7!$u,6!#@P,[O2SF8O3SF9!si/KQF9O3SF:eQF:!%ZqjQ!$H8%!$r~1!-1MJ;`!%37+;K!+Sy$!$s+@!|`$!$E%%!tK&1!$^T&!-15&!#Dw&!s8&Q1<f!#4<%!yL$!$Ck%f0p+01Yp!-1D2!%nFqO8O8Q4OQ9}QEkO2O8!z]$|QF0g02b=!}bNp+02RfAQ2cQ5np+01Ff9O>g02c^SF;!|g,1Q2_eSF<O2SF!#F|0R!#F|CZ!~++SF>!#G#2Z!#G#7J!s1,I!#G#<g02d<SF?QDTQF!#35%!#3i%F!&s$$O1SF@f=QF<!%mM%gQF@O2O6!~l&F=QF@O3Q!ua+BQ28!ua%AO2SFB!ua0S!ua9F8!uU+!#_+3[!uU8K!u`/!uU<Q!uP&A!uP1C!uP+Df>QFA!uP,D!uP/BQFD!uP/CQ2:!uP%EO2SFF!uP0T!x3D\!#L1;\O2SFG!u\6L!ug/!u\DE!u\1G!u\+Hf?QFE!u\,H!u\/FQFHO3Q!,~/,fD!,~+$FI!#9d=]!#9d,F!#oo+SFKO1SFL!#9O1D!,~9$FMQFLO3SFN!sD3]O2SFO!#9p+FJO2SFPO1O3SFQ!#9v2F!#9v,W!#9v4SFRO2SFSO2!#I_%!#NC+!w[3]!w[,1!}Q$TO1SFU!t6$zQ1g!#sG$!uz:!3as-F!#QX+O!'zL$13ESFW!#9l2FTQFKQ!#9X4[p+01MO3SFX!#8m-LQFXO3SFYeSFZQFY!#9[A!3d[$F[!si/NQF[O3SF\eSF]QF\!%w}Y1!$Z^'!#9L1!/9SJA8!%E],!/s=4!s/%WQ8q!{G$!-D7$!#9mM!s+$!/:#6:l!w^$!s1$!/:$'!&rm$!#G:,!x&'!#:'/!s+$!/:/%i!#8N%!/:/nO8SF^QFIf2O6Q<8QFNQFS!zr&FUQFWQF^QFMf1!sE&QQFR!{90!#3I'!{-'SF_O1!z|2!|`&V!zX/!zU4_QFPQF5Q!y|%!y?b!#?_3G!%3ZI!y3%2!xl$Q8p!-<c,!y5%\!y5&!y-H!xt0!#?W$0!vE&!v2&!-nh$!#M/-!xl%!x`&O1!xWmQFO!#U#$_Q2ef>f1g02eFf1Q2c!#>y$f0O5O2i3F2Hr!wj$F!u<$0!$tn$i3G3A1!%Z`$Gi3H2A!%Z<$Hi3I3A!$i8%IO4O4SF`!sY'J3Hms!s@$!&]:%!s2%i3K4__rc!s4$K!t:$Ji3L4Hinv!s4$L!%{D$n211100001012!s/$0!#`d$Ki3M3Hf!tu%M!sSEN2HR!sR$N!sRC!s+$2!sL'0!sL-123000i3O1e!u-$Oi3P5Hacc!uW%Pi3Q4Hac!uK%Qi3R4Hsok!s4$Ri3S3Hfb!s3$Si3T3Hv!s3%Ti3U5Hpin!sk%Ui3V4Hsc!vl%Vi3W3Hs!sx%Wi3X2E!$=V$X!#^b$sQ7KO1!-_2,!0gS'!-<O<!-<s'!-=,+!-=?'?!sS4!0dJ,5mQ7{Q8CQ8EO4SFa!$A_'3SFbO3SFcO3SFdO3SFeO3SFfO3SFgO3SFhO3SFiO3SFjO3SFk!/s}s!%6Y>4sQ>8!%~C$F!&tz&F!&tz/SFm!$~Y+;!%Z<Z!+R5EL!,#},Fn!%RVE!,r$[!,#z;8s!,#B`!0^z<8w!&rh&Fo!t'[!0^&;8y!,rZ&Fp!t'Z!'^T?!'`s1!0ZA~!0ZA$!s+$!']-Ouf6Q1yf0!,fN$!+}O%!&C`$8!&CF%AsQ!&sX%!+}1&!&sI$!0X'~!0X'-!s+$!'Z$6!&WO%2IO2!+}$<!sG$p!/pR/!'N{~2IQ9HeQ!0Vd2Fj!-nJ03QFiQ!0Uy<9PQ9QQ!0Hur!#4{;!%D#:@W!%DV0SFqQ!%5M1>7!,fC,Fr!#5`&!s/+q!s/4!sJ~Q!&4}S!#7>Z9_!%fEC!#7>0s!#7>f!-8#f!%FnS9c!/JUJ!-8_e!-8@,!0@u4!#60w!#5vBQ6NQ1yf2f5O2SFtO2SFuQ5vQ=CQ!-7<&Q1!%`K&5!2fW2!-7R$=!/Hl%f8Q=FO2Q1yQ=FQ@!';+,!s+P!#6N[!%FK0!%FH7I!#67/!0#^O!#6@kO:Q:5eQ!0:Z2Fh!0:Z2FgQ!0:U':9Q!09N~!09N$Q5pQ65!veC,!0'G-!ve~!veBQ:iQ:mQ:nO=Q:oQ:qO6Q:reQ!/eF2FfQ!/`N1FeQ!/L?1FdQ!/&<1Fc!/&<2FbQ!-q@-!#IA+!w>0?!50{%>O2Q4b!'VQ,?!{r1!'WV?!'D;$!s`'_!'WA/`!sn2!xK;!tW$!+7f$Q4g!sg-K!sg3k!'@a1!#<384sQBn!#;N%v!#:1&!s/\!#:g8!%7u+!-K'C!+,79;vO6!#8qY:[!#;:A!&H:$!/;o+!#KOe!-qd~!-p~_e!+xQ^5h!+xQ0!wr;yO6!#;Jm!#;DQ;zQ!+#w&!#JE'!1KE$2Q9qQ:BQ!0<R$60f;O2QD7QD!/5Z&9C!#]/+9!#b`&3!su+!#;9u!#;3A!#JI'L!'rL-!-1u'!,,Ib!'UGr2sQ;}O1!-qR2FaO4eQ!-qB:Q!-q=9FkO3O4SFweQFwQ!-q8$!-q$'FaQ<5O3SFx!-ob5FxO4SFyeQFyQ!-`v'<fQ!-\0-!-L{1!,y}o!#BzA!#YViFsO7SFz!#4[e!#Y+R9c!'Lq&F{!t'C!#XLD!#WiD!,V`,!-K#~!-K#/B!#W1P!#H/$|!#W--=U!#Gr$SF}!#W1+!&sq$=X!#W1$SF~Q!-JE~!-JE-!s+$!#W4>OO2SG0!#H'7O!#H'/D!#W7L!,+jq!-J^8g!,:[~!,:[+!#Aw>!%sv%0!#VR,G1!sE&!s/]!#B&A!,GeE!#AG;!#eFF!+mW~!+mWDa!#4FT5fQ!-<te!&<0\:]!&??^8{Q>B!sd-!-<-~!-<-+!#5?$i3Y4__p7pB013!{bI1uf5!#eX$!$kK$!-<--!-<%&uf<Q!-;|'!0?7$9!+Wx$9xQ!-;g~!-;g:pB113!,;97Q!#5Q6!-;p&!#5L04!+lgK!#4p,!#5ZrnQ=4Q!-7--!-09-!-#V-!,wN~!,wN'!y34!#5r3BLQ!,w/+G2!#5<&!%a'8!,v'E!|R9>?!#OQAMQ5L!+yp+!#5Zf!#4n<!&&GF!'gjD!'g/D!+8F,!,pI0!&%V~!&%VB!/S|+!~~,!-ed26!#bR&!0'{11vQ5!+M<$!,pQ,!s@+z!s@%!,pY$!+8c%w!1Ka+=ZQ6i!#3y$!#B7~!#B7+!#B13p!,p9@!#Nj0!+8h~2IQ!,bF~!#AI=!1;>;~!,bC1G!'_X&!s/]!#A\z!#3RH!#[}6!-c@[!&xzQ5~Q1y!-R#$O2Q!-a[G!&w$C!,]+9!#V_M!/I:l!,OP:!,JU%Q!,Go%!,FA&Q>nQ!,AI$?0Q?1Q?TQ?VQ?[Q?]Q?aQ?cQ?hQ?jQ?lQ?nQ?qQ!+{m$!+{@%!+%8~!+%8~!+%8Y!~6-!#7s1!#7y<!~?-!~9+!&i_'!&h/'BLQ!+p$0G4!}d'4!#>+7!+o0D!+n1D!+l+D!#c29@eO6SG5!#=|Zi!#3&@?F!#|=0G6!#?Y}8~Q!&bY]!'P[?!+j__!+$}?@!-5W^!$43?C\!t$0!+%Z2O!&2t~!#\:6!#MqM!s%'@mQ@sQ@t!#iG/<Q1yf9f8O2SG7!'1X+z!%}B$vQ9:!/6;$Q1uf!1fo$v!0~=&!+i3+6!3c<+f9!3b7+SG8!+i3+!sJ2!07e&SG9!+i0&!sJ-9!/%f%G:fF!sC%!s^&!+NV+G;!#OWU!#C%N!+iVMp!#Oo'!#^L834O2Q!+i_N!$P^$!#C[>H!#;^,!#k?j!+&|/!s+$!&4V'!+&Z~!+&Z~!+&Z'@{eQ@}eQ!+eK<!+e#$A5QA6Q!+apu!#l+e!#kef!#k&~!#k&7!+a8~!+a8/B!#k&K!#jx$!#jg'F~Q!+a'~!+a'-!#35$!#jU=N!$Bc6!+jn=!$3I~2IO4QA<QA=O6QA?eQA@eQ!+_O6AEQ!+^dIAHQ!+]c`Q!+]\I!+[~+!+[I,!+[-3!+Um`QATQ!+R$~!+R$;AVQAYQAZQA]QA^QAaQAbQAdQAeQAhQ!+Mk$!+M`~!+M`~!+M`~!+M`&!#KW_>7Q!+M[0G!1Jc&G<Q!&W7<!//6$!&VY58Q@[!,<Y-6f8Q!,<E&!#L8d!+LAD!#Kt^!+LcF!#J}<!#L,G!#rr+!,3p-!#H;~!#H;5!yUM@m!+K6/ApQ;hO2Q!,2i+!sB'Yf6!#H1$!$h+%3!#Hd1!&TG%f>Q!#He,@u!'S?,8!#G\0G8!'%b+!s8&9!3Ef$!s8-:fE!s8$!#Gc~!#GcRf!+/\536O2QAuQ!+KC++036!#pa7!+KP$fip+01dp+02k!#\@'!#;]1!3rd$!#GY~B212{!s+$!+KA~!+KA~!+KA:AxeQAyeQ!+Ib<!+I;$A~Q!+Hu~!+Hu;!+G[53!#7r2!2IE+y!s/&50Q;2!#7r,!sX<9X!sO&!#8A%=!#8A&=!sY?!t<+8!#9#0>!sd'>!#h>C!+EFZQB8Q!+BX~SG?QB=!'\F,BBeQBCeQ!+6h<!+5n$BIQ!+55~!+558!+2v+P!s/4Q!sJ<!#yd+!#>C&!+2j/!xT+zO3SG@!y]5!t%5!sx54~Q!sa%!y1&A!y1'A!skQ!tn+B!{6/SGB!sv'BQ!+48K!+-hTQBTQ!+'\~!+'\+BVQ!+$k3!zI$QB^Q!'cs3BseQBteQ!'b76Q!'a0+!&XX$B~QC7Q!'[v1!'[k,!'[^&!&wY-CD!&wM+!'VK$!&w3L!{4/!'UJ9Q1c!s%?!x~2!'Sr'!'Sd=COQ!'SK5!sn2!'V+FiQ!'U]5!#F|5!'RpD!&uqD!'PFD!&u1D!'O$D!#F#9?K!#F#G!sd;LQ!,Wb]5b!$7'0!sdRe!'N}_h!'N}0!'L/6!#HSn3!sJ$!'Kt=!{~MCaQCbQCcQCeQ1uQCfQ1yf;!4OK,!2#W%Q9y!#i?$!-uM+t!&uC&9t!'JC&9t!'JC&1vQ?RQCh!#h^&QC!3?1,Q!&ug%!'I}b!#H-S!'IwB!$e>0!'I_Qp!'I]=!#Gv,!&ut%!'IIA!s+$!'I?TCrQ!'BnECwQ!'Ar%!'@7F!'?fC!&tQF!#7h3!zbB!#6f$!'>M=!'=v1!sU@:H!'>|2!#6|5!'>0E!~\9!$w@H!$:YM!#3l:!'=w?!$v/~!$v/:!'='-!$v%~!$v%9FuQ!$v+%!#v'&2!$:8+!-Se'9@!0S}'@!'Xt$uQ;E!-tt$u!1_O$!+]L'!,c;-7O!%M_'GC!#4u'G!+pt%5!25\H!#iz[!$v7E!0,q3!#4$7!$23,!'=WQD3QD4O6Q!'<k-!&u?$Q!&ts%!&t`&!&PF2!&tV^5mQ!&tV8GDQDHQ!&r8+GEdQGEQ!&r33!sN%!&r30!&qI1!&q/+Q!&q&%LO1SGFQDTQDVQDWQD\QD^Q!&[U$DaO9SGGQFx!#Fm%4OQ!&Yo3!sF$O4SG!'ub%DdQ!&Yj1!u6&!&YN-GH!&YN$Q!&Ud9!&TA5!sl'!&TA6QDqQDoQDrQGGO1SGI!&T77QDtQDuQGI!#5`$dO3SGJQ!&S[3Q!&SV0GG!%|m1!&S<7QD{!tJ&KO!%}`%!&S2%QD~!s@&L!&S,IE1Q!u80GJQ!&QiB!ts4!&QO8!tk,!&QO&!tc:!&34D!&Q50M!&Q5&GMO4Q!&NHBE:!uW5;!uW<H!sV$G!&M5G!uW-!&M5%!uW4!tR'<QGI!&Kl,GJQ!&KUB!tR5!&K;7!tR-!sb&!tR2!v{F?Q!vg%!&H4;EDQGI!&G/,GJQ!&Fs?EF!u56!&ER7!u5-!&ER%!u53!t@,!&E5>EH!t@6!&Cn7!t@-!&Cn%!t@0!vMFJ!vM&!&@d;GJQ!&@G?EO!t{6!&>x7!t{-!&>x%!t{1!&>x0EP!s~6!&=S7!s~-!&=S%!s~-!uyFR!uy&!&:ICEV!ta6!&8z4EW!ta/!&7S%!ta0!sf/!&5j-DmQ!&6C+GN!&6CJE\QGF!t?$!&4d8!&1;/DmQ!&3S7GNQ!&3N:!&34/DmQ!&2a7!&2Y@DmQ!&2D,n!%g1%DOQDm!&1E'DmQ!&/a$M!&/a3!&/G0MQ!&-p'Q!&-kCEq!xM&!&'aN!&'G0M!&'G+!&#eMM!&#e,F2f0Q!%Zw&pB!%Zp2!s+$!%Zh%p!%Z`Gp!%ZYGp!%ZSg!tl$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$Wp!%Ya'n10213E12001021113O111!2{b$3!4g,$0i3Z3C1!$h`$Zi3[3C16!s3$[!tf+0!u49i3\3C15!sS$\!%]bD]3C1!zv$3]!uh7!sS1^3C1!%eG$^!t$=i3_3K2!u1%_i3`3K2!t\%`!u1Ea3K2!t\%a!t\Eb3K2!t\%b!sSEc3K2!zh$3c!v3Ed3K2!%^Z$d!sSEe3K2!s3$3e!tUEf3K19!sS$f!sSEg2K!sR%g!sREh2K!uU%h!sR=i3i3HK'!y~$ii3j2H!%aC$ji3k4H!4mv%3ki3l1!s?%li3m3!s>'mi3n3_H!xG%ni3o2Bc!s2$o!vBEp2L!sR%p!u@Eq2C!sR%q!sREr3_H!{~%r!tSEs3_H!zH%s!t$Et3_H!zH%t!t$Eu3_H!zH%u!sSEv3_H!wq%v!tUEw3_H!zH%w!sSEx3_H!zH%x!tUEy2_H!sR$y!yG?z3HM!yG%zi3{2Ms!sY${i3|2MF!s2$|!se+!~4<}2MS!sR$}!sR?2135i3~3ShO!sS$~i403ShCpB0140!t4D413Sh!t5$41!vI?!t5$425Cle!%jE$42i433H1!wZ$43i442!y=%44i453H!+4E$45i462H!t\%6i472Hi!s2$7i482HM!s2$8i492HK!s2$9i4:4reg!vP$4:i4;2SV!s2$;i4<2bt!s2$<i4=3nx!s3%=i4>2tb!s2$>i4?2wk!s2$?i4@3cn!sK%!#Z{$~!s+$4i4A4FpI!u>%Ai4B3FpI!s3$Bi4C4Fps1!s4$Ci4D4FpF!sO%Di4E3FpF!s3$Ei4F4FpS!sA%Fi4G3FpS!s3$Go").
Qed.

Lemma cl_loop : forall n i m wk tb nxt bt SV regs,
  n = Z.to_nat (codes - i) ->
  KC regs -> IM m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.itm_count_k lens lo i) wk tb nxt bt SV -> SVin SV -> 0 <= i < codes -> CLk regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 168 + (lo + i) * 2) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 168 + (lo + i) * 2) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (2 * i) ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x188)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x208)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ IM m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.itm_count_k lens lo codes) wk tb nxt bt SV
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [5; 6; 10; 11; 12]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI HF HS Hblens HdFs HdSF HdSs Hl15 Hlo Hs1.
  fpi_facts FPI.
  induction n as [|n IH]; intros i m wk tb nxt bt SV regs En HK HM HSV Hi HC H10 H5 H12; [lia|].
  destruct (blk_CLT i m _ wk tb nxt bt SV regs HK HM Hi HC H10 H5 H12) as (R1 & m1 & Hms1 & Em1 & HK1 & A10 & A5 & A12 & Hfr1).
  assert (HC1 : CLk R1).
  { destruct HC as (C13 & C14 & C15 & C16 & C17). unfold CLk.
    repeat split; (rewrite Hfr1 by reflexivity; assumption). }
  pose proof (itm_count_k_bound lens lo i ltac:(lia) (arr_get lens (lo + i))) as Hcb.
  assert (Ecnt : itm_count_k lens lo (i + 1) =
                 arr_set (itm_count_k lens lo i) (arr_get lens (lo + i)) (arr_get (itm_count_k lens lo i) (arr_get lens (lo + i)) + 1)).
  { rewrite itm_count_k_step by lia. cbv zeta. rewrite wrap16_id by lia. reflexivity. }
  assert (HM1 : IM m1 (itm_count_k lens lo (i + 1)) wk tb nxt bt SV).
  { rewrite Em1, Ecnt. apply (ITM_cnt_store B); [exact HM | | lia | exact HSV].
    pose proof (Hblens (lo + i) ltac:(lia)). pose proof (Hl15 i ltac:(lia)). lia. }
  destruct (Z.eqb_spec (codes - i) 1) as [E1|E1].
  - exists R1, m1. split; [exact Hms1|]. split; [exact HK1|].
    split; [replace (itm_count_k lens lo codes) with (itm_count_k lens lo (i + 1)) by (f_equal; lia); exact HM1|].
    intros r Hr. apply Hfr1. exact Hr.
  - destruct (IH (i + 1) m1 wk tb nxt bt SV R1 ltac:(lia) HK1 HM1 HSV ltac:(lia) HC1 A10 A5 A12)
      as (R2 & m2 & Hms2 & HK2 & HM2 & Hfr2).
    exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact HK2|]. split; [exact HM2|].
    intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
Qed.

Local Tactic Notation "clreg" string(tag) :=
  rewrite ?zw_not_both;
  first [ reflexivity | f_equal; first [lia | brc | mlia]
        | match goal with |- ?G => idtac tag G end; fail ].

Lemma blk_CL0 : forall m regs,
  KC regs ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x15c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if codes =? 0 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x208)) : word)
                       else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x188)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ (codes <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 168 + (lo + 0) * 2) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 168 + (lo + 0) * 2)
                             /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (2 * 0) /\ CLk R)
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [5; 10; 12; 13; 14; 15; 16; 17]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI HF HS HdFs HdSF HdSs Hlo Hs1.
  fpi_facts FPI.
  intros m regs HK. pose proof HK as HK'. kcb_destr HK. pose proof HS as (HS0 & HS1 & HS16).
  destruct (Z.eqb_spec codes 0) as [E0|E0];
    [ symexF s6a_segs itC1 20%nat [true] NoReads [(25, EVar 32%nat); (22, EVar 33%nat); (24, EVar 34%nat)]
        [(32%nat, 2^9); (33%nat, 2^63); (34%nat, 2^63)] NoRegions [codes; S + 168 + 2 * lo; F + 32] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x15c)) : word) m s6a_rom) R HR Hfr Hms
    | symexF s6a_segs itC1 20%nat [false; false] NoReads [(25, EVar 32%nat); (22, EVar 33%nat); (24, EVar 34%nat)]
        [(32%nat, 2^9); (33%nat, 2^63); (34%nat, 2^63)] NoRegions [codes; S + 168 + 2 * lo; F + 32] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x15c)) : word) m s6a_rom) R HR Hfr Hms ].
  all: try side. all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "CL0-LEFT" G end.
  all: exists R; split; [exact Hms|].
  all: split; [eapply KCb_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  all: split; [intros Hc; first [lia |
         split; [symex_reg HR (10%bv : reg) as A10; rewrite A10; clreg "CL0-a0"|];
         split; [symex_reg HR (5%bv : reg) as A5; rewrite A5; clreg "CL0-t0"|];
         split; [symex_reg HR (12%bv : reg) as A12; rewrite A12; clreg "CL0-a2"|];
         unfold CLk;
         split; [symex_reg HR (13%bv : reg) as A13; rewrite A13; clreg "CL0-a3"|];
         split; [symex_reg HR (14%bv : reg) as A14; rewrite A14;
                 replace (S + 168 + 2 * lo) with (S + 2 * (84 + lo)) by lia;
                 rewrite ?(mod2_of_mod16_both _ _ HS16); clreg "CL0-a4"|];
         split; [symex_reg HR (15%bv : reg) as A15; rewrite A15; clreg "CL0-a5"|];
         split; [symex_reg HR (16%bv : reg) as A16; rewrite A16; clreg "CL0-a6"|];
         symex_reg HR (17%bv : reg) as A17; rewrite A17; clreg "CL0-a7"]|].
  all: fr_weak Hfr.
Qed.

Lemma count_phase : forall m wk tb nxt bt SV regs,
  KC regs -> IM m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.itm_count_k lens lo 0) wk tb nxt bt SV -> SVin SV ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x15c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x208)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ IM m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.itm_count_k lens lo codes) wk tb nxt bt SV
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [5; 6; 10; 11; 12; 13; 14; 15; 16; 17]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI HF HS Hblens HdFs HdSF HdSs Hl15 Hlo Hs1.
  fpi_facts FPI.
  intros m wk tb nxt bt SV regs HK HM HSV.
  destruct (blk_CL0 m regs HK) as (R1 & Hms1 & HK1 & Aregs & Hfr1).
  destruct (Z.eqb_spec codes 0) as [E0|E0]; [| destruct (Aregs E0) as (A10 & A5 & A12 & HC1)].
  - exists R1, m. split; [exact Hms1|]. split; [exact HK1|].
    split; [replace (itm_count_k lens lo codes) with (itm_count_k lens lo 0) by (f_equal; lia); exact HM|].
    intros r Hr. apply Hfr1. eapply reg_in_sub; [| exact Hr]. reflexivity.
  - destruct (cl_loop (Z.to_nat (codes - 0)) 0 m wk tb nxt bt SV R1 eq_refl HK1 HM HSV ltac:(lia) HC1 A10 A5 A12)
      as (R2 & m2 & Hms2 & HK2 & HM2 & Hfr2).
    exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact HK2|]. split; [exact HM2|].
    intros r Hr. rewrite (Hfr2 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)).
    apply Hfr1. eapply reg_in_sub; [| exact Hr]. reflexivity.
Qed.
End Walk.
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
