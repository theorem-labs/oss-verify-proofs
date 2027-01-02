(*                      SPEED edition 3 for           (helper of                         ), proof only, statements
   SAME: the ASan twin's      method (                                    ): its speed block word for word; blk_CT's
   three walks OPEN with one access / stack-region / side-condition goal per sentence (the twin's closers, per goal);
   the Proof-using pins of edition 2 (Set Suggest Proof Using over          's         , the             rule). *)
(*                       Proof-using PINS (            rule (b)) on the 3 Section lemmas, lists from Set Suggest Proof Using over                    (round i6p3). *)
(*                      SPEED edition for           (helper of                         ), proof only, statements SAME by
   kernel compare: blk_CT hides its four context disjunctions (HdFs / HdSs / HdSF / Hpb) from lia during its three walks
   (set .. in, then subst), so the walks side conditions stop case-splitting them (56.5 -> 11.0 s u on the slowest). *)
(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                            2 border Require(s) re-pointed at the twin's D17b/ texts, 20 line(s) changed; nothing else differs *)
(* b1 (                ), seat of             ,             It6a_12 re-walked onto the both image (ASan + UBSan).
   The both count block + 0x8f0 .. + 0x9cc / + 0xbf8: len <= 16 and the wrap check of &count[len] against slot 112
   (~count); sym + 1 goes to SLOT 104 and, shifted by 32, to t5; huff' to t4 (formed branch-free as on ASan);
   count[len] - 1 by `lh` / `sh`; the next symbol's length to t1 behind the checks of &work[sym + 1] (wrap against slot
   80, 2-aligned) and of &lens[..] (wrap, NULL consistency, not NULL, 2-aligned). The slot list on entry holds the
   trip's slot 64; on exit slot 104 is sym + 1 ([SVu]). The both sub-table test + 0x9cc reads low (slot 88) FIRST,
   into a1 (the prelude stores it back), compares huff & mask with `sext.w` of it, and leaves to the prelude + 0x728
   or to the new sub-table + 0x9e4 with t2 = huff & mask. *)
(* I6AF (       ,           ,          ): the footprint-form copy of        's               (       ,         ). *)
(*         (ASan (B),           ): ASan inflate_table's main loop, the count / next-symbol block (            +0x780 ..
   +0x818: huff updated from the backward increment, sym + 1, count[len] - 1 stored as a u16 (lh / sh: the model's
   wrap16); a zero count with len = max ends the loop (+0x9e4), else len = lens[lo + work[sym]]) and the sub-table test
   (+0x818: len > root and huff & mask <> low goes to +0x890). The model's pieces: I6S/S_It0's tr_huff / tr_c /
   tr_count / tr_brk / tr_len / tr_sub. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S Require S_It0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import ItMemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_7. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_11.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_It6a_12 () := KReplay.lz_vm "#$@5C<9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr24I6AF5ItFpA4fi_SC9!s}[LibA5ExecF3rngK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3!vJu5fi_SsC56Stdlib6ZArith6BinInt1Z3add!sC=div!sC=pow!xIyF!u|yFs!s~ys1!u}yI!wA=sub!uByIsC4ELinuxProcessSemantics5Riscv7Prelude5bvmap!|I>N02I45stdpp9bitvector;definitions2bv00I!sg+4Init9Datatypes6option!sH/!}T60!u{o6It6a_73KMbC:!s}_3J6U8Callee6i4cty6!u]25Logic2eq00C8!t8Z8PropExec4getrK!w1D!#4,,!tR-4True01C!se@4BvWf!#6l[2E1:SymEx2Expr2zw!sp_6MemRel4cell!xjj3D6A6Segs6a8s6a_segsK!zU;3nat!#8=-!sE71!zSv4lowv!y\83and00!#30;2le!#:~?1!s`>t!zu9or00K!tY<!sw==pow_le_mono_r!vb<4list01I4!sm&9micromega:ZM!s1';!t&%!v{$!#3L=!sr%0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_soundK!#6P:1!va=bool!zy4!sF31!tZA=!tZ0C!yQ<4find!z6@2!ypF8!sJF5!wlI3!x^E!t`G3!v]<!#=H&2!~_<4lan!#EB<;land_nonnegK!#4#:1!#=0aI6S5S_It09!t<$le_r!v6E4!#5%<mod_pos_b!zR%!spC7!sp<6moduloC;!#91g7ShadowA3SHB!#Ds<mul!#@#9x00I!#Mte7mstepsF!#@ugmkst!#>1t7s6a_romC!~t<andb!vb=ltb!sa=neg!sa>eqb!#AA^9!#B3$Tac6reg_in!#<@A2!#5OA!}n=8ltb_spec!#6Y;8BoolSpec!#?p=8eq!slB7reflect!#IMp7It6a_129low_sx_eqK!#80?!#?A/2!#6[C5Psatz06!sOK2!tLN1!#97?3!#8GH1!#I0i6szwr!#OY-5Lists7ListDef6Forall02I!#IU^!t=%8sidecond00C!stgc_denot!||i3mkE!~Q<3app!~3jNoVals!ssi2F0!usjF0'K!xOo5K!z\i4e!#@P$!tjo1K!#XY?5Instr;branch_!sX$6!sXT1!uvp6!stp;!stp<!#UNe<cell_read_at!#B&<of_nat!#?Zd3rdn!#XFjed!#G`C1!#_a:?!s<26BvBase=bytes_le_to_ZC!#CQ68eq_ind_r!vK<9mod_small!#L;5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!uV9!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#@u;3nat!#Q=-!#<681!#;@e9scs!#;An=!tj%_o!xs$!#JZ7!#b/$!#9di7pins_ok!#U%<prod!#Kr]!#4V6!#Uw=!t<$!#Y/E3!#3;jvv!vgi8vb_go!#?5k8f!sup7rg!su$!#Dhe6region00K!srm!}@g7flat_ok!#Dg<snd!t6f6sok!t5@fs!~jj8!w{&!xr]!#V#,6acc_in!sqg<rng_acc_litZ!ua_7!ua%F7accs_ok!srg8run_accsC=!u`[!#R?<3FXG6itC12!}Nj4RVal!sqi;entry_state!z[<6length!w/g<symexF!#gR%!|fe9sym!u4%!#I$q1!#5Kfs!v|$!#;N`!u_5!#T&f3run!#}X=N00!#yq@;bv_unsigned!sPA5bv_eq!#7Qfreg!~Nc!w_+_reg!#;ljchanged!stjsr_pins!u\f5sr_i!#:[ginv!w?i4s_pc!snf9mem!#Ggd!vF+_lo!#oA9ex01!#O#;tra!woh6sr_ge!uA`!#aF-zw_mo!zMj:!#i9$_sub!u}83not!#g;~ne!#uRE7!#L`75False00".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*           SPEED edition 3: the twin's block below, word for word (                                     l.28-224) *)
(*               (helper for            ;     , text-local): symexF's access goals by the RIGHT footprint fact first,
   through E1/SymEx2F's documented hook symexF_acc_hook0 (#[local] ::=, importers keep the engine's own fail): an access
   whose address holds a fact's variable base (s1, F, S) uses that fact; else the image fact (a literal base); shadow
   bytes the same way among the shadow facts. A lia over a WRONG fact is unprovable, and unprovable xlia runs were the
   cost (one access 28 s in a      ). When the hook fails, symexF_acc's own search runs as before. *)
Local Ltac acc_base x := lazymatch x with | ?v + _ => acc_base v | ?v - _ => acc_base v | ?v => v end.
Local Ltac acc_lit z := lazymatch z with | Zpos _ => idtac | Z0 => idtac end.
(* a division by a literal in the GOAL only (innermost first): its quotient and remainder become fresh variables with
   x = d * q + r and 0 <= r < d, then lia. This text turns lia's own division handling off (its line 26), and
   Z.div_mod_to_equations rewrites every division of the whole context; a lia that fails first was wasted time. *)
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
(*      (           ): TEXT-LOCAL symexF_open = E1/SymEx2F.symexF word for word, except that its six assertions (Hsc, Hpins,
   Hvb, Hfb, Hsok, Hacc) are left OPEN (branch idtac); the main branch finishes in the same sentence. Goals after it: 1 sc,
   2 pins, 3 vb, 4 fb, 5 sok, 6 acc, 7 the main goal. Close them LAST FIRST with the branch tactics word for word:
   6: obS_acc. 5: obS_sok. 4: obF_fb. 3: obF_vb. 2: obF_pins. 1: obS_sc. The engine is unchanged (    (1)). *)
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
(*               (helper for            ;     , text-local): the run's access / range / side-condition assertions as
   symexF_open's obF_acc / obF_sok / obF_sc, with two changes. (1) After the engine's cbn, the address terms
   x * 2 ^ 32 / 2 ^ 32 * 2 ^ 1 (the srai 32 / slli 1 of the index) become x * 2, as in hdx_side; the shadow byte and the
   base table read then match their facts as the extra ones do. (2) A range goal with a division goes straight to dlia:
   this text turns lia's own division handling off, so the engine's lia runs on such goals all failed first. *)
Local Ltac nrm_div := rewrite ?Z.div_mul by lia; try change (2 ^ 1) with 2.
Local Ltac obS_acc :=
  unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn; nrm_div;
  try symexF_acc.
Local Ltac obS_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  nrm_div;
  lazymatch goal with
  | |- context [_ / _] => try dlia
  | |- _ => try (split; [lia|]); try (split; [lia|]); symex_auto
  end.
Local Ltac obS_sc :=
  unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; nrm_div;
  first [ assumption | symex_read_auto | symex_auto ].
(*      (           ): the access / stack-region assertions after one context cut (Z arithmetic and rng facts),
   the plain obS closer as the fallback *)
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
Local Ltac obK_acc := first [ solve [ ob_keep; obS_acc ] | obS_acc ].
Local Ltac obK_sok := first [ solve [ ob_keep; obS_sok ] | obS_sok ].
(*      (           ): one stack-region goal per sentence (                   ): obS_sok's per-goal part, after
   obK_sok's context cut, the plain per-goal part as the fallback *)
Local Ltac obS_sok1 :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  nrm_div;
  lazymatch goal with
  | |- context [_ / _] => try dlia
  | |- _ => try (split; [lia|]); try (split; [lia|]); symex_auto
  end.
Local Ltac obS1 := first [ solve [ ob_keep; obS_sok1 ] | obS_sok1 ].
(*           SPEED edition 3: the conjunct tags. obT tags one goal @id Prop (no new name); obGA / obGS / obGC untag
   ONE goal and run the per-goal part of obK_acc / obS1 / obS_sc on it *)
Local Ltac obT := lazymatch goal with |- ?G => change (@id Prop G) end.
Local Ltac obGA := lazymatch goal with |- @id Prop ?G => change G;
  first [ solve [ ob_keep; cbv beta iota; symex_cbn; nrm_div; symexF_acc ] | (cbv beta iota; symex_cbn; nrm_div; try symexF_acc) ] end.
Local Ltac obGS := lazymatch goal with |- @id Prop ?G => change G; lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end end.
Local Ltac obGC := lazymatch goal with |- @id Prop ?G => change G;
  first [ assumption | solve [ ob_keep; symex_auto ] | symex_read_auto | symex_auto ] end.

(** the update of huff after the backward increment, as symex states it *)
Lemma huff_upd : forall c h, 0 <= c ->
  Z.land ((if c <? 1 then 1 else 0) + -1) (Z.land (c + -1) h + c) = (if negb (c =? 0) then Z.land h (c - 1) + c else 0).
Proof.
  intros c h Hc. destruct (Z.eqb_spec c 0) as [->|Hne]; cbn [negb].
  - reflexivity.
  - rewrite (proj2 (Z.ltb_ge c 1)) by lia. rewrite Z.add_0_l, Z.land_m1_l, (Z.land_comm (c + -1) h).
    replace (c + -1) with (c - 1) by lia. reflexivity.
Qed.
(* both: the same update behind `addw` (a sign extension of a value below 2 ^ 17) *)
Lemma huff_upd_both : forall c h, 0 <= c < 2 ^ 15 -> 0 <= h < 2 ^ 16 ->
  Z.land ((if c <? 1 then 1 else 0) + -1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 (Z.land (c + -1) h + c)) = (if negb (c =? 0) then Z.land h (c - 1) + c else 0).
Proof.
  intros c h Hc Hh.
  assert (L : 0 <= Z.land (c + -1) h <= h).
  { destruct (Z.eq_dec c 0) as [->|Hne].
    - change (0 + -1) with (-1). rewrite Z.land_m1_l. lia.
    - split; [apply Z.land_nonneg; right; lia | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.land_le_r; lia]. }
  rewrite szwrap32_small by lia. apply huff_upd. lia.
Qed.
(* both: low's slot value through `sext.w`, against huff & mask *)
Lemma low_sx_eq : forall a low, 0 <= a < 2 ^ 31 -> (low = 4294967295 \/ 0 <= low < 2 ^ 32) -> a = low ->
  a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.It6a_7.lowv low mod 2 ^ 64) mod 2 ^ 64.
Proof.
  intros a low Ha Hl E. subst a. unfold lowv.
  destruct (Z.eqb_spec low 4294967295) as [E1|E1]; cbv iota; [exfalso; subst low; lia|].
  destruct Hl as [Hl|Hl]; [exfalso; exact (E1 Hl)|].
  rewrite (Z.mod_small low) by lia. rewrite szwrap32_small by lia. rewrite Z.mod_small by lia. reflexivity.
Qed.
Lemma low_sx_ne : forall a low, 0 <= a < 2 ^ 31 -> (low = 4294967295 \/ 0 <= low < 2 ^ 32) -> a <> low ->
  a <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.It6a_7.lowv low mod 2 ^ 64) mod 2 ^ 64.
Proof.
  intros a low Ha Hl E. unfold lowv. destruct (Z.eqb_spec low 4294967295) as [E1|E1]; cbv iota.
  - change (szwrap 32 (-1 mod 2 ^ 64) mod 2 ^ 64) with (2 ^ 64 - 1). lia.
  - destruct Hl as [Hl|Hl]; [exfalso; exact (E1 Hl)|].
    rewrite (Z.mod_small low) by lia. destruct (Z.lt_ge_cases low (2 ^ 31)) as [Hs|Hb].
    + rewrite szwrap32_small by lia. rewrite Z.mod_small by lia. exact E.
    + unfold szwrap. change (32 - 1) with 31.
      rewrite <- (Z.mod_unique_pos (low + 2 ^ 31) (2 ^ 32) 1 (low - 2 ^ 31)) by lia.
      rewrite <- (Z.mod_unique_pos (low - 2 ^ 31 - 2 ^ 31) (2 ^ 64) (-1) (low - 2 ^ 32 + 2 ^ 64)) by lia.
      lia.
Qed.
(* (sym + 1) << 32 >> 31 *)
Lemma div_sym : forall s, (s * 2 ^ 32 + 4294967296) / 2 ^ 31 = (s + 1) * 2.
Proof.
  intros s. replace (s * 2 ^ 32 + 4294967296) with ((s + 1) * 2 * 2 ^ 31) by lia.
  apply Z.div_mul. lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Definition itC12: cfg := CFG [] [] [EVar 1%nat]
  [(addr! (AddrAU.f_inflate_table + 0x9cc)); (addr! (AddrAU.f_inflate_table + 0xbf8))] [].
Definition itC12s : cfg := CFG [] [] [EVar 1%nat]
  [(addr! (AddrAU.f_inflate_table + 0x728)); (addr! (AddrAU.f_inflate_table + 0x9e4))] [].

Section Walk.
Context {M0 : word -> option byte} {S lo codes pb F s1 spb : Z} {lens : arr}.
Variable B : itb M0 S lo codes pb F s1 lens.
Context {ty : codetype} {root mx nx bt : Z} {v8 v18 v26 v3 v4 : word}.
Local Notation IM65 := (ITMEM M0 S pb F s1 65536).
Local Notation KM := (KMb spb s1 pb S lo F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.cty6 ty) root mx v8 v18 v26 v3 v4).
Local Notation SVm st := (SVM S F root ty (t_used st) (lowv (t_low st)) (t_curr st) (t_sym st)).
(* a trip's slot list after the join (slot 64), and after the count block (slot 104 = sym + 1) *)
Local Notation SVt st := ((64, 8%nat, (t_len st - t_drop st) * 256) :: SVm st).
Local Notation SVu st :=
  ((64, 8%nat, (t_len st - t_drop st) * 256)
     :: SVM S F root ty (t_used st) (lowv (t_low st)) (t_curr st) (t_sym st + 1)).
Local Notation NXT := (S + 1384 + 4 * nx).
Local Notation X := (itm_ctx ty lens lo nx root mx).
Let HS := ib_S _ _ _ _ _ _ _ _ B. Let HF := ib_F _ _ _ _ _ _ _ _ B. Let Hs1 := ib_s1 _ _ _ _ _ _ _ _ B.
Let Hpb := ib_pb _ _ _ _ _ _ _ _ B. Let Hlo := ib_lo _ _ _ _ _ _ _ _ B.
Let HdSF := ib_dSF _ _ _ _ _ _ _ _ B. Let HdSs := ib_dSs _ _ _ _ _ _ _ _ B. Let HdFs := ib_dFs _ _ _ _ _ _ _ _ B.
Let Hblens := ib_blens _ _ _ _ _ _ _ _ B.
(* the footprint (I6AF/ItFpA): found by instance search at the call sites *)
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
Local Ltac guards := lazymatch goal with |- @ex _ _ => idtac | |- _ => first [brc | mlia | unfold szwrap; mlia | idtac] end.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.
Local Ltac rg HR q := let A := fresh "A" in symex_reg HR q as A; rewrite A; f_equal; first [lia | brc | mlia].
Local Ltac cell_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : cell sg m ?b n ?x |- _ =>
          replace a with b by lia; eapply (cell_read_at sg m b n x v H);
          rewrite ?Z.mod_small by lia; first [reflexivity | lia]
      end
  end.
Local Ltac km_destr HK :=
  destruct HK as (K2 & K9 & K19 & K20 & K21 & K22 & K23 & K24 & K27 & K14 & K15 & K13 & K8 & K18 & K26 & K3 & K4).
Local Ltac ms_destr HS := destruct HS as (S6 & S5 & S29 & S1).
(* the both NULL-consistency check of a formed pointer: (base != NULL) xor (p == NULL) is not 0 *)
Local Ltac nz_xor :=
  lazymatch goal with
  | |- Z.lxor _ _ <> 0 =>
      rewrite ?(proj2 (Z.ltb_lt 0 _)) by lia; rewrite (proj2 (Z.ltb_ge _ 1)) by lia; cbv; discriminate
  end.
Local Ltac keep Hfr H := match goal with |- getr ?R ?k = _ => rewrite (Hfr k) by reflexivity; exact H end.
(* lens[lo + w], from the lens cells, at the address s6 + 2 w *)
Local Ltac lens_rd Clens i :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?mm (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = ?v =>
      eapply (u16_read_at sg mm (S + 168) 320 (arr_get lens) i a v Clens);
        [lia | apply Hblens; lia | try change (2 ^ 1) with 2; lia | reflexivity]
  end.

(** slot 104 (sym) stored again: the slot list with the new sym *)
Lemma ITM_sym_store : forall CB m cnt wk tb nxt bt' x used low curr sym v a bs,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.ItMemA.ITMEM M0 S pb F s1 CB m cnt wk tb nxt bt' ((64, 8%nat, x) :: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.It6a_7.SVM S F root ty used low curr sym) ->
  a = s1 + 104 -> bs = Z_to_le_bytes 8 v ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.ItMemA.ITMEM M0 S pb F s1 CB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs) cnt wk tb nxt bt' ((64, 8%nat, x) :: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.It6a_7.SVM S F root ty used low curr v).
Proof using B.
  intros CB m cnt wk tb nxt bt' x used low curr sym v a bs H Ea Eb.
  exact (ITM_slot_rep B CB m cnt wk tb nxt bt' _ 104 v a bs H Ea Eb eq_refl eq_refl ltac:(lia) ltac:(lia)).
Qed.

(*           SPEED edition 3: sh_sep first over the Z-arithmetic, rng and amem_rng facts only (its lia runs over
   every amem_rng pair), the plain sh_sep as the fallback *)
Local Ltac sh_isZ T := lazymatch T with | amem_rng _ _ => idtac | _ => ob_isZ T end.
Local Ltac sh_keep :=
  repeat match goal with
         | H : ?T |- _ => lazymatch type of T with Prop => idtac end; tryif sh_isZ T then fail else clear H
         end.
Local Ltac sh_sepk := first [ solve [ sh_keep; sh_sep ] | sh_sep ].
(*           SPEED edition 3: blk_CT's middle-case sweeps for ONE goal, in their order (hypothesis names as parameters) *)
Local Ltac ct_sw2 Clens w' st HS16 :=
  try side; try sh_rd; try sh_sepk; try symex_read_auto; try lens_rd Clens (lo + w'); try cell_rd; try nz_xor;
  try (lazymatch goal with |- ?x mod 2 = 0 =>
         first [ replace x with (S + 2 * (404 + (t_sym st + 1))) by lia
               | replace x with (S + 2 * (84 + lo + w')) by lia ];
         apply (mod2_of_mod16_both _ _ HS16) end);
  guards; try symexF_acc.
(* the same in two parts, for a goal whose guards alone is most of the time (the first part leaves that goal open) *)
Local Ltac ct_sw2a Clens w' st HS16 :=
  try side; try sh_rd; try sh_sepk; try symex_read_auto; try lens_rd Clens (lo + w'); try cell_rd; try nz_xor;
  try (lazymatch goal with |- ?x mod 2 = 0 =>
         first [ replace x with (S + 2 * (404 + (t_sym st + 1))) by lia
               | replace x with (S + 2 * (84 + lo + w')) by lia ];
         apply (mod2_of_mod16_both _ _ HS16) end).
Local Ltac ct_sw2b := guards; try symexF_acc.
(** CT (both), +0x8f0: len <= 16; huff from incr (t4), sym + 1 (slot 104; shifted by 32 in t5), count[len] - 1; then
    +0x9cc (len kept, or the next symbol's length, in t1) or +0xbf8 (a zero count at len = max: the loop's end) *)
Lemma blk_CT : forall st regs m tb,
  KM regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.It6a_10.MSRk S st regs -> IM65 m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_count st) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_work st) tb NXT bt (SVt st) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_incr2 st) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_incr2 st < 2 ^ 15 ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_sym st < 288 -> 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_len st <= 15 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_huff st < 65536 -> 1 <= mx <= 15 ->
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_c st = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_len st <> mx ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_sym st + 1 < 288 /\ 0 <= lo + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_work st) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_sym st + 1) < 320) ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x8f0)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_brk X st then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0xbf8)) : word)
                          else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x9cc)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ IM65 m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_count st) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_work st) tb NXT bt (SVu st)
   /\ KM R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_sym st + 1) * 2 ^ 32) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_huff st)
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_drop st) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 1384 + 4 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_next st)
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_len X st)
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [6; 7; 10; 11; 12; 16; 29; 30]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI HF HS Hblens HdFs HdSF HdSs Hlo Hpb Hs1.
  fpi_facts FPI.
  intros st regs m tb HK HSt HM H11 Hi Hsym Hl Hh Hmx Hnext.
  destruct (ITM_sh B _ _ _ _ _ _ _ HM) as (ShS & ShC & _).
  destruct (ITM_map B _ _ _ _ _ _ _ HM) as (MS & MF & Ms). unfold mapped in MS, MF, Ms.
  pose proof (ib_amS _ _ _ _ _ _ _ _ B) as AmS. pose proof (ib_amF _ _ _ _ _ _ _ _ B) as AmF.
  pose proof (ib_ams _ _ _ _ _ _ _ _ B) as Ams.
  pose proof (ITM_lens B _ _ _ _ _ _ _ HM) as Clens.
  pose proof HM as HM'. destruct HM' as (_ & _ & Cw & Lw & Bw & _ & _ & _ & Cc & Lc & Bc & _ & _ & Fs).
  unfold fcells in Fs. apply Forall_cons_iff in Fs as [C64 Fs].
  destruct (SVM_cells _ _ _ _ _ _ _ _ _ _ Fs) as (_ & _ & _ & _ & _ & _ & _ & C80 & _ & _ & C104 & C112 & _).
  assert (HSVin : SVin (SVt st)) by (apply SVin_b; reflexivity).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_count, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_brk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_len, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_sym. fold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_c st) in *.
  cbn [x_max x_lens x_lens_ofs itm_ctx]. rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.wrap32_small (t_sym st + 1)) by lia.
  set (c := arr_get (t_count st) (t_len st)) in *.
  assert (Hc : 0 <= c < 65536) by (apply Bc; lia).
  assert (Etc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_c st = wrap16 (c - 1)) by reflexivity.
  pose proof (wrap16_range (c - 1)) as Wc. change (2 ^ 16) with 65536 in Wc.
  pose proof HS as (HS0 & HS1 & HS16).
  pose proof HK as HK'. km_destr HK. pose proof HSt as HSt'. ms_destr HSt.
  destruct (Z.eqb_spec (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_c st) 0) as [E0|E0]; [destruct (Z.eqb_spec (t_len st) mx) as [El|El] |];
    cbn [andb negb].
  all: match goal with
       | E : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_c _ = 0 |- _ => assert (C1 : c = 1) by (rewrite Etc, wrap16_mod in E; mlia)
       | E : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_c _ <> 0 |- _ => assert (C1 : c <> 1) by (intros Ec1; apply E; rewrite Etc, Ec1; reflexivity)
       end.
  - (* zero count at len = max: +0xbf8 *)
    try set (DFs := (F + 160 <= s1 \/ s1 + 256 <= F)) in HdFs; try set (DSs := (s1 + 256 <= S \/ S + 7176 <= s1)) in HdSs; try set (DSF := (F + 160 <= S \/ S + 7176 <= F)) in HdSF; try set (DPB := (pb = S + 136 \/ pb = S + 140)) in Hpb.
    symexF_open s6a_segs itC12 60%nat [false; false; false; false; true]
      [RVal (EVar 43%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 40%nat)]
      [(6, EVar 32%nat); (24, EVar 33%nat); (20, ELit 2147450880); (11, EVar 34%nat); (29, EVar 36%nat);
       (15, EVar 37%nat); (9, EVar 44%nat)]
      [(32%nat, 16); (33%nat, 2^63); (34%nat, 2^15); (35%nat, 2^9); (36%nat, 2^16); (37%nat, 16); (40%nat, 2^16);
       (43%nat, 2^64); (44%nat, 2^63)]
      NoRegions [t_len st; F + 32; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_incr2 st; t_sym st; t_huff st; mx; 0; 0; c; 0; 0; 2 ^ 64 - 1 - (F + 32); s1]
      NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x8f0)) : word) m s6a_rom) R HR Hfr Hms.
    (* access: 6 conjuncts, one per sentence, last first *)
    6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
    11: obGA.
    10: obGA.
    9: obGA.
    8: obGA.
    7: obGA.
    6: obGA.
    (* stack regions: 5 conjuncts, one per sentence, last first *)
    5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; obT).
    9: obGS.
    8: obGS.
    7: obGS.
    6: obGS.
    5: obGS.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    (* side conditions: 9 conjuncts, one per sentence, last first *)
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; nrm_div; obT).
    9: obGC.
    8: obGC.
    7: obGC.
    6: obGC.
    5: obGC.
    4: obGC.
    3: obGC.
    2: obGC.
    1: obGC.
    all: try subst DFs. all: try subst DSs. all: try subst DSF. all: try subst DPB.
    all: try side. all: try sh_rd. all: try sh_sep. all: try symex_read_auto. all: try cell_rd. all: guards.
    all: try symexF_acc.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "CT-LEFT-B" G end.
    exists R; eexists; split; [exact Hms|].
    split.
    { eapply ITM_sym_store; [eapply (ITM_cnt_store' B); [exact HM | | exact Wc | exact HSVin | | ] | lia | reflexivity].
      - lia.
      - lia.
      - apply bytes2_eq; unfold szwrap; rewrite Etc, wrap16_mod; mlia. }
    split; [eapply KMb_frame; [| exact HK' | exact Hfr]; reflexivity|].
    split; [rg HR (30%bv : reg)|].
    split; [let A := fresh "A" in symex_reg HR (29%bv : reg) as A; rewrite A;
            first [rewrite huff_upd by lia | rewrite huff_upd_both by lia]; reflexivity|].
    split; [keep Hfr S5|]. split; [keep Hfr S1|]. split; [keep Hfr S6|].
    fr_weak Hfr.
  - (* zero count, len < max: the next symbol's length *)
    destruct (Hnext E0 El) as (Hs1' & Hli).
    set (w' := arr_get (t_work st) (t_sym st + 1)) in *.
    assert (Hw' : 0 <= w' < 65536) by (apply Bw; lia).
    assert (Hl' : 0 <= arr_get lens (lo + w') < 65536) by (apply Hblens; lia).
    try set (DFs := (F + 160 <= s1 \/ s1 + 256 <= F)) in HdFs; try set (DSs := (s1 + 256 <= S \/ S + 7176 <= s1)) in HdSs; try set (DSF := (F + 160 <= S \/ S + 7176 <= F)) in HdSF; try set (DPB := (pb = S + 136 \/ pb = S + 140)) in Hpb.
    symexF_open s6a_segs itC12 80%nat
      [false; false; false; false; false; false; false; false; false; false; false; false; false]
      [RVal (EVar 43%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 40%nat); RVal (EVar 45%nat); RVal (ELit 0);
       RVal (EVar 41%nat); RVal (ELit 0); RVal (EVar 42%nat)]
      [(6, EVar 32%nat); (24, EVar 33%nat); (20, ELit 2147450880); (11, EVar 34%nat); (29, EVar 36%nat);
       (15, EVar 37%nat); (21, EVar 38%nat); (22, EVar 39%nat); (9, EVar 44%nat)]
      [(32%nat, 16); (33%nat, 2^63); (34%nat, 2^15); (35%nat, 2^9); (36%nat, 2^16); (37%nat, 16); (38%nat, 2^63);
       (39%nat, 2^63); (40%nat, 2^16); (41%nat, 2^16); (42%nat, 2^16); (43%nat, 2^64); (44%nat, 2^63); (45%nat, 2^64)]
      NoRegions [t_len st; F + 32; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_incr2 st; t_sym st; t_huff st; mx; S + 808; S + 168 + 2 * lo; c; w';
                 arr_get lens (lo + w'); 2 ^ 64 - 1 - (F + 32); s1; 2 ^ 64 - 1 - (S + 808)] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x8f0)) : word) m s6a_rom) R HR Hfr Hms.
    (* access: 11 conjuncts, one per sentence, last first *)
    6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
    16: obGA.
    15: obGA.
    14: obGA.
    13: obGA.
    12: obGA.
    11: obGA.
    10: obGA.
    9: obGA.
    8: obGA.
    7: obGA.
    6: obGA.
    (* stack regions: 9 conjuncts, one per sentence, last first *)
    5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; obT).
    13: obGS.
    12: obGS.
    11: obGS.
    10: obGS.
    9: obGS.
    8: obGS.
    7: obGS.
    6: obGS.
    5: obGS.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    (* side conditions: 31 conjuncts, one per sentence, last first *)
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; nrm_div; obT).
    31: obGC.
    30: obGC.
    29: obGC.
    28: obGC.
    27: obGC.
    26: obGC.
    25: obGC.
    24: obGC.
    23: obGC.
    22: obGC.
    21: obGC.
    20: obGC.
    19: obGC.
    18: obGC.
    17: obGC.
    16: obGC.
    15: obGC.
    14: obGC.
    13: obGC.
    12: obGC.
    11: obGC.
    10: obGC.
    9: obGC.
    8: obGC.
    7: obGC.
    6: obGC.
    5: obGC.
    4: obGC.
    3: obGC.
    2: obGC.
    1: obGC.
    all: try subst DFs. all: try subst DSs. all: try subst DSF. all: try subst DPB.
    all: rewrite ?div_sym. all: try change (2 ^ 1) with 2.
    (* the sweeps, one goal per sentence (19 goals before the main goal), last first: ct_sw2 = the same
       tactics in the same order; goal 2 in two sentences, ct_sw2a then ct_sw2b *)
    19: ct_sw2 Clens w' st HS16.
    18: ct_sw2 Clens w' st HS16.
    17: ct_sw2 Clens w' st HS16.
    16: ct_sw2 Clens w' st HS16.
    15: ct_sw2 Clens w' st HS16.
    14: ct_sw2 Clens w' st HS16.
    13: ct_sw2 Clens w' st HS16.
    12: ct_sw2 Clens w' st HS16.
    11: ct_sw2 Clens w' st HS16.
    10: ct_sw2 Clens w' st HS16.
    9: ct_sw2 Clens w' st HS16.
    8: ct_sw2 Clens w' st HS16.
    7: ct_sw2 Clens w' st HS16.
    6: ct_sw2 Clens w' st HS16.
    5: ct_sw2 Clens w' st HS16.
    4: ct_sw2 Clens w' st HS16.
    3: ct_sw2 Clens w' st HS16.
    2: ct_sw2a Clens w' st HS16.
    2: ct_sw2b.
    1: ct_sw2 Clens w' st HS16.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "CT-LEFT-C" G end.
    exists R; eexists; split; [exact Hms|].
    split.
    { eapply ITM_sym_store; [eapply (ITM_cnt_store' B); [exact HM | | exact Wc | exact HSVin | | ] | lia | reflexivity].
      - lia.
      - lia.
      - apply bytes2_eq; unfold szwrap; rewrite Etc, wrap16_mod; mlia. }
    split; [eapply KMb_frame; [| exact HK' | exact Hfr]; reflexivity|].
    split; [rg HR (30%bv : reg)|].
    split; [let A := fresh "A" in symex_reg HR (29%bv : reg) as A; rewrite A;
            first [rewrite huff_upd by lia | rewrite huff_upd_both by lia]; reflexivity|].
    split; [keep Hfr S5|]. split; [keep Hfr S1|]. split; [rg HR (6%bv : reg)|].
    fr_weak Hfr.
  - (* non-zero count: +0x9cc, len kept *)
    try set (DFs := (F + 160 <= s1 \/ s1 + 256 <= F)) in HdFs; try set (DSs := (s1 + 256 <= S \/ S + 7176 <= s1)) in HdSs; try set (DSF := (F + 160 <= S \/ S + 7176 <= F)) in HdSF; try set (DPB := (pb = S + 136 \/ pb = S + 140)) in Hpb.
    symexF_open s6a_segs itC12 60%nat [false; false; false; true]
      [RVal (EVar 43%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 40%nat)]
      [(6, EVar 32%nat); (24, EVar 33%nat); (20, ELit 2147450880); (11, EVar 34%nat); (29, EVar 36%nat);
       (15, EVar 37%nat); (9, EVar 44%nat)]
      [(32%nat, 16); (33%nat, 2^63); (34%nat, 2^15); (35%nat, 2^9); (36%nat, 2^16); (37%nat, 16); (40%nat, 2^16);
       (43%nat, 2^64); (44%nat, 2^63)]
      NoRegions [t_len st; F + 32; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_incr2 st; t_sym st; t_huff st; mx; 0; 0; c; 0; 0; 2 ^ 64 - 1 - (F + 32); s1]
      NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x8f0)) : word) m s6a_rom) R HR Hfr Hms.
    (* access: 6 conjuncts, one per sentence, last first *)
    6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
    11: obGA.
    10: obGA.
    9: obGA.
    8: obGA.
    7: obGA.
    6: obGA.
    (* stack regions: 5 conjuncts, one per sentence, last first *)
    5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; obT).
    9: obGS.
    8: obGS.
    7: obGS.
    6: obGS.
    5: obGS.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    (* side conditions: 8 conjuncts, one per sentence, last first *)
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; nrm_div; obT).
    8: obGC.
    7: obGC.
    6: obGC.
    5: obGC.
    4: obGC.
    3: obGC.
    2: obGC.
    1: obGC.
    all: try subst DFs. all: try subst DSs. all: try subst DSF. all: try subst DPB.
    all: try side. all: try sh_rd. all: try sh_sep. all: try symex_read_auto. all: try cell_rd. all: guards.
    all: try symexF_acc.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "CT-LEFT-A" G end.
    exists R; eexists; split; [exact Hms|].
    split.
    { eapply ITM_sym_store; [eapply (ITM_cnt_store' B); [exact HM | | exact Wc | exact HSVin | | ] | lia | reflexivity].
      - lia.
      - lia.
      - apply bytes2_eq; unfold szwrap; rewrite Etc, wrap16_mod; mlia. }
    split; [eapply KMb_frame; [| exact HK' | exact Hfr]; reflexivity|].
    split; [rg HR (30%bv : reg)|].
    split; [let A := fresh "A" in symex_reg HR (29%bv : reg) as A; rewrite A;
            first [rewrite huff_upd by lia | rewrite huff_upd_both by lia]; reflexivity|].
    split; [keep Hfr S5|]. split; [keep Hfr S1|]. split; [keep Hfr S6|].
    fr_weak Hfr.
Qed.

(** SBC (both), +0x9cc: a1 = low (slot 88); len <= root, or huff & mask = low: the prelude +0x728; else +0x9e4 with
    t2 = huff & mask *)
Lemma blk_SBC : forall regs m h len low,
  KM regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw h -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw len ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (s1 + 88) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.It6a_7.lowv low) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (s1 + 32) 8 (2 ^ root - 1) ->
  0 <= h < 2 ^ 16 -> 0 <= len <= 15 -> 1 <= root <= 15 ->
  (low = 4294967295 \/ 0 <= low < 2 ^ 32) ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x9cc)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if (root <? len) && negb (Z.land h (2 ^ root - 1) =? low)
              then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x9e4)) : word)
              else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x728)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.It6a_7.lowv low)
   /\ (root < len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.land h (2 ^ root - 1)))
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [7; 10; 11]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI Hs1.
  ltac2:(KReplay.run1z (kr_t_It6a_12 ()) [] "#,Wfp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g0000p,3RNGp,1Sp,1Fp,2s1p,3FPIO5g001GS1!sI-g002OS11g002mS12Q!s%$g003RS13Q!s7'!s%-3Q13g0047S14O1O1S15O1S16O1!s$,S17!s3+!sS$\!tc>Q!t^'g0064S18g006QS19!tn&6nS1:Q11!tL$!tA&;!s6$3!s6+<O2S1=O2!sM'!s%M3!s%I!uZ$>O1S1?O1S1@!ud/!ul,A!s=7!sI1B!ts&7!v9&7K!v9Gp,1F!uR7!wh%!u{&CO1S1DO1S1E!t@+3g008b!t1GQ18Q!w:$FQ!vh%!tx'EO1S1F!sp$::!t{I2s1!wP@!u#&GO1S1HO1S1IO1S1JO1S1K!sA%LO1S1M!tC$;R!u5I!t>>L!wN5NO1S1Og00<iS1P!yNL3!w:'3!s2-!sA+!uN&QO1S1RO1S1S!tG3!s$9Q1OO2!uc$=F!wrM!u':3!s+-!s82!w7$TO1S1U!t]A!xo0!sk+!yw$VO1S1WO1S1X!yv&>^g00?JS1Y!sI&Zg00?hS1[Q1YQ1KO1S1\O1S1]O2S1^Q1]g00@KS1_Q!sI&HO!vV$`O1pB1000g00@mS1aQ!s%$g00AKS1bp,3spb!v0&2pb!vB%2lop,1Fg00BbS1cp,2tyO1p,4rootp,2mxp,2v8p,3v1!s+$26p,2v3p,2v4f4O?g00D2S1d!tf%DLS1ef5g00ESS1fQ1Z!#3q&6!ts%gg00F6S1hg00FRS1i!sI$gO2dO3O2g00G5S1jf3O1O3Q!s|$Q1ef6Q!sr,!y5$kQ1hQ!sc&k!sc&Q!s^'g00H?S1lg00IGS1mf6Q18!|e0X!t[%nO2S1og00JbS1pQ!s%7g00KAS1q!sW%rO1S1sO1S1tO1S1uO1S1vO1S1wO1S1xg00K`S1y!tU$5Q1lQ1mf7!tK0!}\$zO2S1{Q1xQ1PQ1:Q1;!w7&O2S1|!sN$4O1O2S1}O5g00M8S1~g00MSS20g00MoS21f7O2S22g00NMS23f7!sp%!sd$IO1S24O2S25O2O2Q1~Q22Q20f7!sE$>O1S26!s@+0!t@'!tT,27Q20!s5&Q26O2S28!we$NiS29!w_$af8!xJ'!s%P!#84C!xi%!tf$21f8O2Q23f8!uT'zO2!s$%g00OCS2:!u6-Q1|O2S2;!s9$|!sX&!u4%<O2S2=g00O^S2>!s>$!ue'g00PES2?g00PeS2@O1g00QQS2AQ!s3&R1S2BQ1a!s3%OS2C!s3+mS2Dg00SQS2E!s;'T<S2Fg00T[S2GQ2Gg00U;S2Hg00U[S2I!}K%VFS2JQ1aQ21O2S2Kg00ViS2LQ!s<%1;O2S2MO4g00WPS2NO7g00X0Q!t6&Q2HO2S2Og00XRf0f2g00YDS2Pg00Y^S2Qg00Z>S2RO2S2SQ1dQ!s9%^f0f2O2Q2RO3dg00[!tR&f1O3O4S2Ti204__ffpB2120i218__varmap!s8$1i225__wit!s5$2Q23Q21!t}$f0i237__arith!sD$3S2Up-0!t0$?!vl$Q!vt,[iS2VQ1af!uv$WQ!vt,\GS2X!u_,FQ!ve$Q!v`$\kS2Y!sB7Q2D!s=9I!tM$!vs%!|h+2Zg00]OS2[g00^6S2\!sF$!|B$]O4Q2NO7S2^g00^YS2_!t$7f3O6S2`O7S2ag00_=S2bQ2GO1!tXBKQ2[Q!t3-cO8Q2OQ2T!w8%!w+%!v{%i244__x1pB0124i254__p!s4%5S2d!vy&!}z0f0O2S2e!vs%f!|S&!s3$g!#8l$pB1124!s+$5S2hf0Q28!{p&f2O3!w~%O5Q!|4$!~a,Q!x8;Q!x%,Q!w|9Q!ww;`!vHB]!vH$!z_%6O2!vP+iO7S2jQ!w5+i!v`=!vX%!vP%!vM+f1Q20f0!s{%2S2kQ20f1!s5$!vB5f0Q27!v?6O4!w?$;Q2=O2Q!#46$21g00__S2lf<Q1}O2S2mO2S2n!sC$m!s9&o!#=/$!#5:'Q2lf!w~$O2Q29!wy&!s3$gO2S2p!tb%!sA$g!sD&!xS$qO2!sg,2f1O2!u6'S2rQ2p!sC,3f2!sC,g00`=!t?%f0n20010!s#$12!s-%0i261b!vQ$6i271a!s1$7!u'&2r!v5$6!s+$7f0f=Q1}g00`b!ti&=!td+!ud%s!yMtcQ2`O7!xm,c!xmIS2t!|?-qf1!w$$!{{7uf0Q23f>Q25O2f>f6!xd+3O3i281H!s5$8g00a<!xX$Q2tQ!s]'=!s]%=f5!s]'!ux]aQ!#3ZLg00bNS2v!|I'ZO3S2w!|C+x!vDKy!t}'!#3D%Q1Pf1!#69-zO2S2{!vW7|f0Q2=Q1|f1!vQ+4!|7&nQ2oO2g00c1Q1yf;O1!#@?,KO1S2!yE$~!vE5!#<i$!vJ,!v$CLg00cXS3!u<%MQ1\O3S31!v$&!u{;!#:g%2~O2f0!x]'!}Z+g00d;S32!u1'2~O2S33O!s]$33!s6$O2f;Q!#H7AQ!#H2S@O?Q1~!#G2+A!#G2&;Q1hO3S34O2Q1j!tD%!#Ar&!sT51Q1TO1S35!s\&6!s\&2s1!s[@3!s^$O1!s]&7!s]'!t:?F!sS&8!sS$g00d[S39!t5CDO1S3:!t8+;!sc$Q18p,1S!#I/&!#NP1R!#Df12O1S3<!t5>W!t,+=!t,'!t073:!sy,g00enS3!#;T$2loO2!t5%?!uDAV!vS-@!t:&!xi'O1S3A!se>S!s`+B!u{-F!#F{$1S3C!tIA3!#M;$3D!tQ-E!w~&1F!wM@6O1S3!x,'G!sZ&!#J3$!s];26!sU&H!y1'mx!t2?3D!tc+I!wJ,9!yi$!#SA+O1S3J!tw>HO1S3K!sn&LO2!|P$!sV>U!tC+MO2!|x%!sT>2Q!v[0N!sY%26!sY;<!sO&O!tW%3O3!s~9G!sy+P!sP%4O3!#L>&!s$9g00fKS3QQ1^!s%$~g00feS3RQ1m!#a-'h3S3Sp,2fxfC!t<$\!{4-!#be13!s893:O1S3T!|^2!zh$!#X;/S3V!u8&WfBg00i:S3XO5Q!tN'0Q2Q!#Ua$jTS3Yg00k2S3Z!#Av&@!uH$kOS3[g00kmS3\Q2lfAQ1}O2f?O2O1O2!u97!ts%!tY2]!tY&^!sX4!ue2!#\c1!s5$!uc7!t,1_!t,&`n!#AY&20000fBQ3X!#D-&!xU+0!xU-VO1S3a!sd&bO2S3c!{N$yf?!t&$!#9M$3!v3-!sn,1!sn-5O1S3d!sn&eO2S3fQ1jQ2lfB!vO$O1O3!#DK%1[Q1ZO1S3gQ!#OQ&lJS3hf0g00mWS3iQ3gQ3eQ!s/%!t2,!}D'!s?&3bQ2?Q3gO1O3S3jO3O3S3k!w|$n7S3lO3S3m!t|,2f1O2S3nQ1efEf1O2!t_'i291!#DX$9!{/%i2:1RpB012:O2f<!si,CQ!#:`@DQ!#:J?DQ!#:2?DQ!#9|%Q!#9w5DQ3;O2Q!#9$3DQ3=O2Q!#813DQ3@O2Q!#7b3DQ3BO2Q!#7>3DQ!#6v>DQ!#6`ADQ!#6R?DQ3IO2Q!#5}3DQ!#5g:DQ!#5T;DQ!#5<;DQ!#5-7DQ!#4sK!su0E!x>AE!x>AE!x>?E!x>:E!x>:E!x>:E!x>:E!x>@E!x>CE!x>AE!x>:E!x><E!x>=E!x>=E!x>9E!x>KQ!#:+,Q!#:#,!#8R'GQ3WfFQ!#8f6Q3YQ!#8\+DO2Q3[Q!#8R$E!#8R$C!#8R%3^Q!#6w3F!#6w3!#6W'C!#6W6D!#6W'!#67'F!#6723gQ!#5#'!#4v$I!#4v-!#4q-!#4l'0!vT,G!{4AH!{4AH!{4?H!{4:H!{4:H!{4:H!{4:H!{4@H!{4CH!{4AH!{4:H!{4<H!{4=H!{4=H!{49H!{4L!ss/I!wuAI!wu?I!wu:I!wu:I!wu:I!wu:I!wu@I!wuCI!wuAI!wu:I!wu<I!wu=I!wu=I!wu9I!wuI!#4%CKQ3WfJ!#4%EH!#4%-I!#4%$G!#4%=J!#4%<G!#4%6H!#4%4J!#4%DM!#4%NK!zkAL!zk?L!zk:L!zk:L!zk:L!zk:L!zk@L!zkCL!zkAL!zk:L!zk<L!zk=L!zk=L!zk9L!zkJ!sq/M!wT?M!wT:M!wT:M!wT:M!wT:M!wT@M!wTCM!wTAM!wT:M!wT<M!wT=M!wT=M!wT9M!wTG!#3?COQ3WfN!#3?EL!#3?-M!#3?$K!#3?=N!#3?<K!#3?6L!#3?4N!#3?DQ!#3?NO!zJ?P!zJ:P!zJ:P!zJ:P!zJ:P!zJ@P!zJCP!zJAP!zJ:P!zJ<P!zJ=P!zJ=P!zJ9P!zJH!so/Q!w5:Q!w5:Q!w5:Q!w5:Q!w5@Q!w5CQ!w5AQ!w5:Q!w5<Q!w5=Q!w5=Q!w59Q!w5E!~WDSQ3WfR!~WFP!~W/Q!~W%O!~W>R!~W=O!~W7P!~W5R!~WEU!~WOS!z':T!z':T!z':T!z':T!z'@T!z'CT!z'AT!z':T!z'<T!z'=T!z'=T!z'9T!z'F!sm/U!vs:U!vs:U!vs:U!vs@U!vsCU!vsAU!vs:U!vs<U!vs=U!vs=U!vs9U!vsC!}vDWQ3WfV!}vFT!}v/U!}v%S!}v>V!}v=S!}v7T!}v5V!}vEY!}vOW!yi:X!yi:X!yi:X!yi@X!yiCX!yiAX!yi:X!yi<X!yi=X!yi=X!yi9X!yiD!sk/Y!vY:Y!vY:Y!vY@Y!vYCY!vYAY!vY:Y!vY<Y!vY=Y!vY=Y!vY9Y!vYA!}BD[Q3WfZ!}BFX!}B/Y!}B%W!}B>Z!}B=W!}B7X!}B5Z!}BE]!}BO[!yO:\!yO:\!yO@\!yOC\!yOA\!yO:\!yO<\!yO=\!yO=\!yO9\!yOB!si/]!v?:]!v?@]!v?C]!v?A]!v?:]!v?<]!v?=]!v?=]!v?9]!v??!|fD_Q3Wf^!|fF\!|f/]!|f%[!|f>^!|f=[!|f7\!|f5^!|fEa!|fO_!y5:`!y5@`!y5C`!y5A`!y5:`!y5<`!y5=`!y5=`!y59`!y5@!sg/a!u}@a!u}Ca!u}Aa!u}:a!u}<a!u}=a!u}=a!u}9a!u}=!|2DcQ3Wfb!|2F`!|2/a!|2%_!|2>b!|2=_!|27`!|25b!|2Ee!|2Oc!xs@d!xsCd!xsAd!xs:d!xs<d!xs=d!xs=d!xs9d!xs>!se/e!u]Ce!u]Ae!u]:e!u]<e!u]=e!u]=e!u]9e!u];!{PDgQ3Wff!{PFd!{P/e!{P%c!{P>f!{P=c!{P7d!{P5f!{PEi!{POg!xSCh!xSAh!xS:h!xS<h!xS=h!xS=h!xS9h!xS<!sc/i!u:Ai!u::i!u:<i!u:=i!u:=i!u:9i!u:9!zeDkQ3Wfj!zeFh!ze/i!ze%g!ze>j!ze=g!ze7h!ze5j!zeEm!zeOk!x0Al!x0:l!x0<l!x0=l!x0=l!x09l!x0:!sa/m!tq:m!tq<m!tq=m!tq=m!tq9m!tq7!yyDoQ3Wfn!yyFl!yy/!$_,$fk!yy>n!yy=k!yy7l!yy5n!yyEq!yyOo!wg:p!wg<p!wg=p!wg=p!wg9p!wg8!s_/q!tW<q!tW=q!tW=q!tW9q!tW5!y>DsQ3Wfr!y>Fp!y>/q!y>%o!y>>r!y>=o!y>7p!y>5r!y>Eu!y>Os!wM<t!wM=t!wM=t!wM9t!wM6!s]/u!t;=u!t;=u!t;9u!t;3!x`DwQ3Wfv!x`Ft!x`/u!x`%s!x`>v!x`=s!x`7t!x`5v!x`Ey!x`Ow!w1=x!w1=x!w19x!w14!s[/y!sv=y!sv9y!sv1!x#D{Q3Wfz!x#Fx!x#/y!x#%w!x#>z!x#=w!x#7x!x#5z!x#E}!x#O{!vl=|!vl9|!vl2!sY/}!sY9}!sY/!wECp+01@Q3Wf~!wHF|!wH/}!wH%{!wH>~!wH={!wH7|!wH5~!wHDp+01B!wKN!uh&!vX6p+01A!v[/g00nW!tk'~O2g00o9S3o!u%-~O2Q20f~!#Kt&2!vM-~O2O3!s6,!tG$O2Q2QQ!si/!tD$!sl$!s0$!so-!x$EGQ3Wp+01!$LU$S3p!x-6f!wz,p+01!$MK$p+01CO2S3qO1S3r!x-9!t$,!x17!si%!x45p+01!$M]4!sr%1}O2S3s!x=C!$Mf9S3t!x@-1!tA1B!we%]!t:&D!t:&u!sB+10?S3v!t9$aQ!s>'3Q3\!s3+2O2Q3q!wf$!sN+s!uE%!|VHK!wT&!$D$$S3w!wT5[f2O1!w2;J!w2@G!w2:H!w28J!|FH!$Dl9S3x!w/0!v&%!t#%G!yV+EO3S3yg010b!sB&H!w;&zp+01F!$|%&!s%$3iQ2@g01!s'%lS3{Q1ag013US3|!sJ$!zC${!sR$!s7%pQ1q!#3a$!s6%qO2O3O3g014>O2S3}!$xF&O3S3~!%2E+14jS4!tI$!s+%!$x\%f3!s64!%2k$2O2S41O4O4f1!sYJ3O2O4O4O4S42!$}$C!%-/@g015HS43Q!%2n%!%-4,44!$}b+!%$~S!%/ME!$~6$!tE%>O2S45Q2ZO3!tM&!%%f-!tLQ!%4j85O6!tdA45Q2[Q!$|r+YQ1>!xK$46!ta6!up]L!t21?O1!uj-O8O8S47!%%0Bi2;4__x!s4%;i2<4__x3!s4$<!s+$5!{d0!|O$f0f!uD$8!}y$g!%2`$1Pf3Q1!%%`&!#B]%f5Q20f4Q2<!#Bn&!%/O$!$~{$f3!%%=,?!s]'!}z+000S49!~1-!%&J$;!s+$<!s+$5f0Q2;Q1|!~/%!}s%!$R1%1f{f|O7S4:!%$`$f|f0O5!#5e&zQ32g015oQ1zQ32!#4I%F!%$m&4;O2!%$g$3S4<g017=S4=g017^S4>g018lS4?Q1mp+01Jg01:8S4@p+01Kg01;BS4A!t5$iQ1a!#59%!s3&+01H!s1,I!s1%Q1}!s/&!tY+G!tY+B!sm'2s1Q2?!y$$O3S4CO3S4DO3!s$%g01;_S4E!s0$<lS4Fg01>5S4GO4S4HO3S4Ig01??S4Jg01@MS4KQ!%I09!s%dxO1S4LO1S4MO1S4NO1S4OO1S4PO1S4QO1S4RO1S4SO1S4TO1S4UO1S4VO1S4WO1S4XO1S4YO1S4ZO1S4[O1S4\O1S4]O1S4^O1S4_O1S4`O1S4aO1S4bO1S4cO1S4dO1S4eO1S4fO1S4gO1S4hO1S4iQ1nQ1xQ4KQ!s<%jO4S4kQ3iQ!xB$A[S4lQ3lg01BiS4m!sO$!sy$n!s1$!t#$oO4S4p!sZ%Q4JQ4iQ1z!s|'!t?$qO4S4r!sH'lQ2Rg01C[S4sg01DM!sO$!tm$tQ4qO2S4ug01E[Q2}g01F!su$4jO2S4vO2S4wO4S4xQ2?Q4!#3K%yO3S4zO3S4{g01H7S4|!zG'Q1oQ1x!yX-4Bp+01CQ2P!ys4!}1%3>Q3Kg01IGS4}!x#&~O2S50O2S5!}I%8Q3QQ2AQ1`O1S52Q5!#I4'_Q52O1S53g01IgS54!tW&KQ1jQ18g01JmS55Q!|%%LQ!{|?I!s1,J!{|<H!{|&Q!{d$56!{d'Q4EO3Q4FQ!{U$57Q4iO2S58Q1nO2O1Q1xO4g01L7Q52f!uQ$9!#GV%ag01LYS5:f0O1Q55Q57!wE$O3O2i2=2bspB012=O2eQ!~P,Q4HQ4kO4eS5;Q4=!xX$IQ4pQ4zf5Q23Q55!sI$nO2!s1'oO2!sj6p!sj$<!sj-rQ4yQ!xA/!%RL$}Q1}p+01Bg01MVS5=!v?&!#7;&Q1}f0O3i2>1z!u$$>Q1!%;~@!#9U?wQ43Q!%;I'!#9:@!tR-Pf!%Gt'O2S5>Q5>O3!#7c$f0Q1|O!s_%3!x@$}Q51O2g01N4!s3%g01NWQ1~Q2sQ23!sG'S5?!#92%!s<'!zy-Q3KO2S5@O2S5AO2S5!#GI$OBQ2sQ5?!s+$Bg01Ok!se$sQ2Pp-0Q2sO2O3g01PQ!u-$a!t$$af0i2?1x!uM$?!s9%!y8%Q6Q23!%D#$S5CO1i2@1y!sM$@!sS&!wg$!|v&1}O2Q51Q5Ag01QTS5DQ!#<0+!s%+:!t?$!se'!s19:!tl'P!tV%R:S5E!td+R]S5FQ1:!%G%%4O2i2A1m!sc$Ai2B1n!s1$BQ1;Q1;!tk';O2Q50Q5@Q!tf83>!tfE!sJ$!tf+Q!ta'Q5FQ3>!t\,!tW%!tR&!wr$!#47&!w{$GQ4~!#4+$SAg01SfS5H!tV,4}Q4}!tN:5H!so&4}f0O1!t8&?Q1xQ3KQ5GO<OBOBO<O6Q1!%Gen^!#EeF!#Cl'S5I!#CoEx!}@D2LQ!%Ba'O!#CXC!v]$~Q2e!%Ng%<O2S5J!|P&{Q23Q2z!%BR%!#B:-!}U$f}O2!%ER'3O6!#8I$!#8A-53Q!#842Q58!%<M%Q1xO4Q!#6Y+Q!#6T0!#Lf$!tu%!#6N6rO4eS5K!#5b,!#;>'!#XE%a!#6K&u!#6V+wO2O3S5L!su4xO4eg01TES5M!sw%O2S5NO6!s$%g01TfS5O!sZ/!#=J%kQ4{O3O4S5PeQ5Pg01V3S5Q!sB$!t2'KQ57O3S5R!s['x!s/'!#>9'!#>d'k!#=U,5SO3O3S5TO3S5Uf0O4Q!tR+KQ57Q5UO4S5VeQ5VQ2:!#RG%!#RD%Q3GO2S5W!$#<<!sM%!%4R%k!%5V$5XO2S5YQ1j!u_$!tU%Z!s\<g!s\$O2S5[!sY&K!sY%\!sY536O2S5]!#y5$!$~C$S5^g01WGS5_O2S5`O2S5aO2fTQ2:Q5ZQ5ap+01F!s4$\Q5`p!#I1$:Q5^Q5_ftQ1h!#QI$!#V>-!ui$Q!#?0'M!#?0?J!s1,K!#?0;I!#?00b!#?09cQ4n!#V}$!t[-Y!t[&5c!#=m$!sD1[!sD-t!sD4]!sD-i!sD&5_!#Li$O2S5deQ5deg01WcS5eQ5c!w/&ig01Y1S5f!#8I$YQS5gO2S5hg01Z_S5!uT$5gQ3FQ4nO4S5jQ3iQ5hQ!s@+1kQ4oO4S5k!s@4gQ4tO4!s=335Q4iO4Q2?Q5h!xI%l!vC%S5mO3S5neS5oQ5n!zf$!#OB%!#a,'S5p!#Z~+Q24O2S5qO2S5r!v+$!sU'!yu$2S5sQ23!wx%!sQ%!sh$u!sQ3LO2S5v!sQ&LQ25O2S5wO2S5x!sQ'!#>c&!sB%yO2S5z!sm/!xq,J!#My&5{O2S5|Q23Q5{!s9&}O2S5~!tN0!{H$2S60!uN$2s!%T4-@O!sA$!s'$2O2S6!xD%S64O2S65O2S66O2S67!%^/$5pQ5qQ2dQ!%a|0p+01CO!%XIcj!%XII]Q!%jR'24!#ZM'!%X;I68!to'kQ23f1!si$!#T\35S69f!%a=,!uX0O4!v&$uQ67!s/$sQ5t!%[U+0!xR&6!#`4$Lp!#cG$!#Do%68Q!t$$5v!sC5!s~&xQ66!s/$vQ5w!%\U,!|`%25!s~%Mp!#a9$!w;c!%f#\!#Zf1I!|y$6:!#?+&6;!#?+,6;!%f/U3f0Q!%t}%!wp%5O!%f+9!|v'M!v:7!vu&zQ65Q2:Q2sQ5yQ2yQ!%]R+p+01A!vi~!#B/0!#AmD!vc+!vSU5J!%]7$2z!vM>;!uj3!vA&~Q6!s/%|Q5!%cg-!#4&+KO!#4&%6<!#9}$6<f~!zC~!zCG!#E:&S6=!z0/=!~oK>!z35~!z3-~!~}9?!z6'Q6<!u~2!vl%63Q5_!s/$0Q62!v:t!%dAC!%sw+Q2`O7S6@!%j^S!%j[,3!%nB%f1O2S6A!%je7f0!#9k%!&%5'MO2!#9c,!%TN$>O1O1S6B!#9p$C!#pL%aQ32!s[&zO2Q21O3S6DO2!&1F&Hs!s8$E!z$+!z'w!w1Ug01[?S6F!zM'!%yj$MO2O3S6G!#jn2!uk$!#ib&!#kn:4O6S6HO7O7S6I!#;XN!#74/@!#jt-!x[Hi2C4__p!s:%C!w$,!{}$!xF'f0!uT$S6JQ6CO2!%sk$S6K!|:%61!|:7!s+$Cf0Q6D!y^%!#?x%!xI/4S6L!|K+1hO4S6M!#Gu&!#Gw%!%k]'1[bS6N!#Gy%N!#Gy?K!s1,L!#Gy25{!#Gj$6O!#Gj86PQ4cO2S6Q!#6P$6Q!#?T$2!#Bt/6NQ6PQ4dO2S6R!sO&R!sO>eO2S6S!sO&SQ!&0|+!sO3fO2S6T!sO&T!sO>gO2S6U!sO&U!#4j&!sO6hO2S6V!sO&V!ws$O2!#I;,!x9%WeQ6Weg01\lS6XQ6PQ3iQ5fQ5HQ1aO2S6YQ5i!s4%Q4cQ24O4S6ZQ3iQ!s@0d!s@&[!s@4eQ25!#I'$!s=0f!s=9gQ2~!s=6hQ61!#IY$6YO1S6\O3O3S6]!x9'S6^O2S6_eS6`Q6_Q1hQ5_eQ5_eS6ag01^;S6b!yY&O!yY@L!s1,M!yY36<!yY&c!yY8Q6\O2S6deS6eQ6dQ2:g01_JS6f!#S?%O!tP&P!tP@M!s1,NQ!#O~:LO!#O~-6g!{::hQ5ig01`XS6iQ2Qg01adS6j!#l}&!#7K'!&A~%S6kO3S6lQ3lO4S6mO4S6n!#:u%!%xx%{O2!#8A-6k!#t0%S6o!#7I[!#:I-!%{KCQ!#6|2z!#6|$p!#AzV6A!uN'8f!#:%$!#5$6Q!#9~f!#8'J!uU26kO2O3Q2[!#_C,!uXI!#7~16K!#7y%!w{-!#7c:Q!#7D&S6q!#75$!vD'Q55Q6h!#nv$6r!vP&!t#%Q6r!t$,O2eg01c0S6sQ6hQ6lO2eQ2Qp-0g01d;S6tQ!zP$Q6mO3g01dXS6u!|5+6hg01ebS6v!sL-S6wO4Q!sv&wO2!$1G,101eQ6neQ1hO4g01f?S6x!st-!#5&%!sr$O2S6yQ6mQ2?Q6yO1S6zO3S6{O4S6|eS6}Q6|Q4=Q5f!s%$g!#5]%~Q5HO2S70Q70!sr$~Q5Hp-0f0!sM+p-0f1g01gNS71!$3u%5iQ1]Q5H!#bb&!#[a&V!~a@S!s1,T!~a<R!~a072!~a8f1O2f0O2O1f!#k@%D1si2E1kn200112@00012112D12E!s:&7!s:'@12B!y^$7S73Q5i!ul%Q5i!ug%Q4iQ1nO4Q1xO4S74Q3i!v<$!sN8z!sN+5Q2?Q70O1S76O3S77g01hYS78!vR%!#Dz&!#xt%4~!u}%!#jh%~O2S79Q!&+q`Z!&9,+3KO2S7!#N?&!&+i<!&Dq+3KO!&+n'S7;!~lC!#IFV]!#5>6nO2O3S7<!ty+!#3LD7<Q7:!#3D$6GO!$1K+!#k_F0f!#D/&nO2S7=!~E+7=!uy$Q6J!#6+%124f0!#e/%!v5'>O:Q!{kDQ!{k@N!s1,O!{k<M!{k1?!#;N87@!#4`$7A!#|X-O2S7BeQ!s&'4=Q70Q73Q75Q76Q!zM5{!zM/79Q!xj~!#:l'!xTG6p!xTgzO2S7C!xT,C!xTD!xQ>7A!#pz-O2S7DeQ!s&'5M!w/%O2!#oG%ijS7E!so&7@!#3L%74Q77O3S7FO3S7GeS7HQ7GQ2PQ2A!#3D%IQ7FO2S7JQ1dQ7Ig01k6S7KQ1mg01lCS7LQ4WQ2RQ3iQ2QQ3l!s/&2R!w|$QO1O3S7MO3S7!z'%_Q5gO1g01mbS7OQ4jO1S7P!sA-Q7OQ4qO!$4O$!s9%O1S7QO3O3S7Rg01nmS7SQ3VQ5mQ6^g020?S7T!{L=O!s1,P!{L<N!{L1U!{L'O2Q6{O5S7VO7Q!vG%WdQ7Wg020_S7Xp,2fxQ1mQ!v$%7NQ7R!tg%Q6{!#9_-!td3P!s1,Q!td<O!td1Y!td'S7ZQ4E!}3%Q3V!&'A%3V!&Z0&\Q3VO2dO3S7[p+01RQ3Xg0220S7\g023?S7]Q3_O1S7^Q3iQ5gQ4KQ1qO1!s4-!$ED%1S7_!s<-rO1S7`!s7-sO1S7a!s7-tO1S7b!s7-uO1S7c!s7'o!s/'u!sI-xO1S7d!s7'i!s/'v!s/'j!sR,4OO1S7e!s7-PO1S7f!s7'n!s@-RO1S7g!s7-SO1S7h!s7-TO1S7i!s7-UO1S7!t=/VO1S7k!s7-WO1S7l!s7-XO1S7m!s7-YO1S7!tV/ZO1S7o!s7-[O1S7p!s7-\O1S7q!s7-]O1S7r!s7-^O1S7s!s7-!x,$t!s7't!s@-a!x6/4b!|[%!|X$!yR$u!{C+!s$VS7vQ2?g024MS7wO1Q1pQ4hO1S7xQ!#Pb$!#Qr'!#Qa71O!#Qa7!s=8g!&3T6!s%~!s%IN!#O0$!s${S7!&@+$7z!#TT711Q!sG$!sB41qQ!sY7!}}&!sB9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=84L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=%!#\v$!s$cS7{!s1,|!t:$iQ6lQ2?Q6i!#@2$}Q2?!#Qx%6iO2O1S7~!sF'Q3iQ5fQ70Q5gO2S80Q5!#NE$gQ75Q4q!u5%!s=04Q4j!#_5$80!t/$8!s'$2O9S83Q5U!#Bj%2PQ5fg025YS84Q2A!$2;$2S85Q5iQ!s9,Q!s[$O4S86!#lM$85g026hS87!#?c+2R!#?f%!#AU,Q!#AP$7Z!#@W&88Q!$3J&8Q86O3dQ2Sg027oS89Q1[f0O1Q1[f1O1Q!$-'%[f2O1f1f0!$Fh+28MS8:!&]j$Q!s/$1O2O3S8;!$_C%!#n@$8:!&@+$!s/%0O2!sh&[f3O1!sA$!$_P%S8<Q8;!sB&4O1!t$$!sB&g0297f2!tO%!&^l:F2b!#HF$Fi2G2b!&ev$G!s+$BS8=Q!uR48!$UO$F!s+$G!s+$BS8>f0Q1\Q3WQ1jQ3VO1S8?!$?Q&V!#pg'8:!sK%!uO$Q1\Q8?O2O3dO4pB2128S8@f6f5f4f3f2Q5=Q7IQ7F!s+$!#HS&!#N]$T!#N]?Q!s1,RQ!#DQ:P!#DQ-!s$'!#NZ08A!$IG$H1l!v/$HS8Bf1Q7K!yQ688O7f0O6ON!$f^-g029[S8CQ8Ag02:fS8DQ83O1S8E!y+%~Q!&Fs&Q!&Fn$2<0S8Fg02=>S8GQ5mg02>LS8HO2S8IQ8EO2O2Q3lO3S8J!$5%%!$e['V!yd'K!$e^-!tV%?US8L!#\g%SQ8AQ83O4!$hN:TQ!#F~$S!$hN$8M!$hN,!$6<$!uG$@_S8N!uG&OO2O1g02AgS8PQ8A!se$g02C4S8Q!sJ&RO3!$hg%O!$pb/!$j1/8C!xS&U!xS@R!s1,S!xS<Q!#I~/8S!xV:TQ!wV0!vw5W!vw'U!vw2Q!vr+TQ8T!vr@U!$lB%T!vr&V!vr5TQ!ve%Q8PQ8T!s|&!vS9!$m\FV!t@&U!t@&W!t@-3`!s@,!$m>:!&]8$!$m>4S!$m>7U!$m>GXf1O2S8X!$mA58Y!y$,f0!x|3W!x|@T!s1,U!x|<S!x|1Z!x|:[!x|CY!u:%\O3S8]!y#<VQ8[!y#@W!we&!%l[$S8^!y#5[!y#/[!s|&!y#3!vE0X!vE@U!s1,V!vE<T!#5pE_Q8Ef1!vB51e!#:q$S8`!vK&Z!|I'a!vH<WQ8_!vH@X!vH&W!vH&b!vH+1!vH'_!vH/_!s|&!vH1!|AGZ!t8&Y!t8&c!|A4Y!|A@V!|A:W!|A8Y!|AH\!$vY98d!|>0!xq+Z!xq@W!s1,X!xq<V!|81e!xt:fQ8Ef3!xt86!xt%g!u:&!%iU%S8h!xt<Z!u5&[!u5@X!s1,Y!u5<W!u51i!u5:j!z3@[!xy&!%ln$S8k!xy+4!z3'j!z3/j!sS%!z33!v957!v9%l!v9&^!v9'm!v9<[!v9&\!v9@Y!s1,Z!v9<X!~;Fn!v6@\!v6&[!v6&o!v6+5!v6'n!v6/n!sS%!v60!}AG^!t6&]!t6&p!}A4]!}A@Z!}A:[!}A8]!}AH`!x%%q!}D7r!}D0!xb29!s_%sQ8qO3S8t!xY<^!xY&_!xY@\!s1,]!xY<[!{l1u!x\:v!x\@_!wL&!%kt$S8!%,`+8!x\'v!x\/v!sS%!x\1!uW/_!uW&`!uW@]!s1,^!uW<\!{2Fx!uT@`!uT&_!uT&y!uT+9!uT'x!uT/!v1&!uT-!{0Gb!t4&a!t4&z!{04a!{0@^O1O1S8{!{36_O2S8|!{66a!{6&S8}!{9Ad!zX%~!{9690!#9W0!x1'a!x1&b!x1@_!s1,`!x1<^!x1&S91!ze%9!#~k8S93!x7@c!w%&!%jO$S94!w%+<Q!$]N-c!u%@`!s1,a!u%<_!u%+5!z7>96!yN-96!tj%!yN0!u?9d!u?&c!u?&7!u?+=Q1j!#n:$98!sH,O4S99!$m,+!s{-!sa3!uz+d!uz@a!s1,b!uz<`!}0E9:Q7^!uw+:!u$%2?Q7wO1O3S9;!v#Be!v#&d!v#&<!uD+>Q!uw%!s@%O4!zv%ef0O1Q99Q8=Q!#W5'`Q98!#W,&_!#W,2`!#W,'98!#W,09=!#7`&!#r~$_!#r~,_O2dO3Q98O3S9>Q5=Q1]Q98!|b$!u@9g!u@&!%iY$S9?!u@+@f0!s?,O!$54$6S9@f1Q3`f0O6!sy;f!sy&e!sy&A!sy+?!#3X%!s@%O4g02D=S9B!#4SCh!sy&g!sy&C!#4S3g!#4S?d!#<]9e!#<]7g!#4M&9D!#4M@j!#F{99E!#4J&f@Q2:!{`1!w$-!u2&!%mu41ef@Q3bO2S9F!u<,!%n&%S9G!u?4dO2S9H!sd,AQ3eO2S9I!uL,!%n@&S9J!#`/'9K!uO01efBf1O2S9L!uX&!%nR5S9MO2S9NO2S9Of0Q2:Q9GQ9Ng02DWS9P!u6+!$mG$3a!'Uh+3a!z^%3geS9QO2S9R!~[0g!~[@d!s1,e!~[<c!#5W'S!~^=g02E5S9TQ7vQ9QO2!~h$1jQ9SO1S9Uf<Q9QO1S9V!}U$]Q9UO2O6!vC&9RQ9UO3!|k&1j!tJ,d!tJ+WO1!sC$dQ1]!#S7$!sH%e!x0%!|Z%g02F?S9X!zb/!x&&!xh$Yf0O6i2I3A1!$+h$I!w2$KQ9MQ9HQ!w0+!'/-&3d!w0-d!w0-ZO2S9[!w00h!w0@e!s1,f!w039W!vv=Q!vq&Z!vq&9Jf=Q9ZO1!vf'J!vf/[Q9J!vf+9D!vO2!zs%h!#Fx,0126!so'DO2!zl$!{M&\!vI%J1A!vG$Ji2K2_H!sY$!{H&f:f1g02GMS9]f1Q3kQ3kQ2Sf0O5O2i2L3Hr!#:F$L!s+$9O4O4S9^O4O4i2M3Hms!t$$M!#7'$i2N4__rc!s4$N!sX$Mi2O4Hinv!s4$O!%$u$n211100001012!s/$0!t4%8i2P3Hfr!s3$P!sSEQ2H!''j$Q!sRC!#3~%!sL&0!sL-12?000i2R1e!u-$Ri2S5Hacc!uQ%Si2T4Hac!uK%Ti2U4Hsok!s4$Ui2V3Hfb!s3$Vi2W3Hv!s3%Wi2X5Hpin!sk%Xi2Y4Hsc!$5Q$Yi2Z3Hs!sx%Zi2[1G!s1$[!#Eo<!%Os6Q2R!%OtE!%NK-ei2\2Eq!s5$\f0O1g02H^S9_Q3y!s3$I7Q!%N=;Q3}Q3~O3!$9Q'!%L'Cg02JU!$8~744O6!$KF'4!$JaH;!s+$!%GF648g02K!%F3%Q!%F<BQ!%Er19_Q4<O1!%%w,!%@'%!%#r,!%??,3lQ4sQ4uQ4wO4S9`!#sh'3S9aO3S9bO3S9cQ!%:A19bQ!%9g19aQ!%'=-!sp,f0Q9_Q5LO1!%&|29`O4eQ!%&l+Q!%&g99cO3O4S9deQ9dQ!%&b$!%&R'9`Q5TO3S9e!%%~59eO4S9feQ9fQ!$zD$!$Wh$!$VA$!$KT$!$;@$!$;,&!#pi2!$:{13l!$:{+O3S9gQ7RQ!$8o+9hdQ9hQ!$8j3!sN%!$8j0!$7n1!$7T+Q7\Q7]Q3]O1S9iQ7v!#F2&Q7xQ7|Q7}Q!#z~,82O9S9jQ9e!|k&2PQ!#yy3!sF$O4S9k!#yy&Q!#yt1!tp%!#yX/9k!#yX$Q!#ui8!#t76!sl'!#t76Q8CQ8AQ8DQ9jO1S9l!#t,7Q8FQ8IQ9l!#sk+9mQ!#sT3Q!#sO09j!#I<1!#s57Q8N!tJ&n!#SU'!#s'$Q8Q!s@&o!#r~I8TQ!u809mQ!#qPB!ts5!#q67!tk-!#q6%!tc:!#6];!#pt0^p!#pt-!#oH:8[!uF5!#moA!uF5!#mU7!uF-!#mU%!uF4!tR'_Q9l!#lA,9mQ!#kyB!tR5!#k_7!tR-!#k_%!tR2!vj=c!vj4!#kE'!#it48fQ9l!#h],9mQ!#h=?8j!u86!#fd7!u8-!#fd%!u83!t@,!#fD>8n!t@6!#dn7!t@-!#dn%!t@0!vP=p!vP4!#dT'!#c$49mQ!#bi?8v!t~6!#a87!t~-!#a8%!t~1!#a808x!s~6!#_b7!s~-!#_b%!s~-!u|=z!u|4!#_H'!#]k<93!td5!#\7596!td-!#Zx&!td0!sf/!#Z^2]O1S9pp!#Z^/q!#Z^J9:Q9i!#Im$!#Y57!#Xs0!t4$!#Xs7q!#Xs/^Q9p!#Xs&]!#Xs2^!#Xs+p!#Xs/!#Xp0]!#Xp,]!#Xp%p!#K@+pQ!#W{$^!#W{3!#Wa0!wq$!#Wa&Q!#W\:!#WB0!sZ$!#WB'!#UnL!s^$!#Un'9Of0Q!#KS$!uV$!#KL%!s+$!#KD%!s+$O!#J;GP!sLH!#K/c!tl$R!s+$S!s+$!#Ft$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$!#J>R3l!#J>R!s/$\f0O1n10212612901021112R1112B!tW$6!s+$9!t]=!%y@6Q2RQ!%xzG!%wN-ei2]2E!#Ov$]!{o$!%:@$B!#TK%O2!#Gh&!#GO&E!#Ty%F!#Ty?C!#Te%21!s/3!#W]'B!#W]'r!#da>sO3S9t!#JS,lQ2RQ4mQ4n!%D$$9u!#JA-v!%\T+E!%ao/BO1Q9rf!%Wt&!tU0!%aI-!%O~:!#^O$!$cU,G!uw@D!uwEC!#gWEwQ4iO2!$cM-!%Q@89w!%`n'!x:$!%Q@0EQ9s!%`h$!x<&9tQ!vU,!%4Y$55!sK$o!%Q:$9s!%JA$!sl49uO4eQ!%Q2$9t!$`b$!#LR+!sI$!#M=+v!#M=$xeQ9xQ!%Py1FQ9wO3!#MJ&uQ5SO3S9y!#MJ0FQ9wQ9yO4S9zeQ9zQ!%PJ1!'K[$S9{!%PJ@HQ5XO2S9|!%Oa%E!yB%}!sN536O2S9~!%Oa/:0!%Ft$:1O2fOQ2:Q9}Q:1p+01AQ2:Q!sF$fo!%OI'!s|,!tf$!yH,H!yH@E!yHED!yHE:2!%OB5!uo$Q55Q:2!%OB5!ue$!sD'!%N|2S:3eQ:3eQ5eQ:2!vC&!%Mh$!%NJ'kQ!%MY$S:4O3S:5eQ:5Q2:Q!%M'4FO2S:6!%F+%F!%M'$:7O2S:8!sQ/!uh,E!#3'&:9O2S::Q23Q:9!s9&;O2S:<Q6!sl$!+&S%!%KJ9f}O!%H22!+'K+!sB+!%=1$:8Q:=!s/$6Q:7!%I11G!%I1'G!%=i+!sz,!u_'G!sJ4!t&&<!%A{%::Q:;!%A{-4;!xI&;fy!s~,>Q!%?1,4;!sF2O4Q!%5_&Q!%211!z0%I!z0@F!z0<:9!yy?>!%5Q$:?!%34$:?!%5$9:>!%5Q$:@!sO&@!sO>gO2S:A!sO&A!v&$!sO9hO2S:B!sO&B!%4W4S:CeQ:CeQ6XQ:>Q!$Tz$!$a>-!%2f$S:DO2S:EeQ:EQ6aQ!%2O'J!vR@G!vR<4;!#hp=6\O2S:FeQ:FQ2:Q!%2B'J!tC&K!tC@H!tC6!%{k+!wd2GQ5i!%%~&!%1q$nQ6kO3S:H!%1_$:IO4S:J!%1_0oO2Q!%1J~!%1J/!$zt'!%14^nO!%14@Q!%-K6:G!$xi$:K!sg&!$uV%:K!%-K/Q6sQ:GQ:H!%-F'Q!%-A':IO3Q!%-<'JQ:GQ!%-7':IO3S:L!%-7$:GQ:L!%-74:J!%-7$Q!%-2'!sj$3iQ6yQ:IQ6zO3S:MO4S:NeQ:N!$zH&!%,^?!$|li!yx0!$|M9f!%,:1!%,0Q:OQ74!$|`8!%+/,O!$|`%!%#@H!%|rG!uR0!%|S::P!#BO3O2S:QeQ!s&'!$zm$:OO2O6!$Y9+:PQ!$zf+6O3S:RO3S:SeQ:SQ2PQ7IQ:R!#PV$!#fQ47!%=Z$!$yj&PQ7QO3S:T!$^z%:4Q:DQ!$yL>J!uX7!%f{'O2Q:MO5O7Q!tc%UdQ:U!#g947MQ:T!t;&:M!y'-!t=4K!t=6!%GN+S:V!#gn5M!#gn&!$x28!$w}'!$wu'!$wm'!$we'!$w]5KQ1w!sj,!$wZ4KQ4M!$t-+!$vH&!$wW'!$wO4!$wG'!$w?'!$w7'!$w/'!$w#'!$vw'!$vo'!$vg'!$v_'!$vW'!$vO'!$vG'!$v?'!$v7+KQ4`O1Q!$ula:W!#kg-!#;G4!$hO$!s6$iQ:H!$hH+!#l5/1O9S:XQ9y!{I&!#l56!sF$O4S:Y!#l5:!yl%!{/5:V!zU&S:Z!#lQ,:Y!#lQ<:R!$c<5!%HmG!zh1!%H]8S:[f0!#~-%H!$bp5!|+%Z!#m_::[Q8DQ:XO1S:\!#m_<GQ:4Q8HO2Q:\O!#mg':!$#i%!$1Y+!'Z^5Q!#af-NQ:[Q:X!$89<O!}-&!']Y3!#Ia%[Q8N!t}&!$9H':!sX&8Q!s@&_!#n:I!wQ%!%KnG!wQ1!%KO9:`Q!vc0!v>5R!v>BOQ:`!v>@P!$7A%O!v>:`Q!v6-`!sy&_!#o]P!t=-Q!t=&P!t=3!$6I$P!#Z:&!$8U7M!$8U9N!$8U7P!$N4GS!$8R8!#qB8!xN%R!xN@O!xN6!%4%+!xN2a!xNCT!xNBQQ:a!xN@R!w7&Q!xN:a!xN/a!sy&_!#re8!uu%S!uu@P!uu7Y!uu:bQ:\!#s],!uu+!$`o'U!uuBRQ:b!uu@S!uu&!']_1!#t0&:b!uu/b!sy&_!#t0IV!z~4T!z~@Q!z~:R!z~8T!z~9!#zk0!zj4!$oHP!wm0!$o%9Q:\!#v7,!wj,gQ!$k02!wa0U!tV&!%NqG!yE1!$Ne9:c!xY5!#|@,!#w:&:c!xB/c!tZ%!xB3!uC3lQ8\!uC>V!uC&!$m?G!vs1!$lx9:d!uC6!#}=+!#x=&:d!uC/d!tZ%!uC0!#6tFY!{l&X!#6t8X!zt@U!zt:V!zt8X!#6tG[f1O2S:e!#6wA!wi0sQ!sV3!wi0Y!wi&!$hpG!wi1!$hQ9:f!wi6!$#\+!#{$&:f!wi/f!tZ%!wi1!$#B0!tv%!$hYG!tv1!$h:9:g!tv6!$$:+!#{x&:g!tv/g!tZ%!tv-!y_G]!y_&\!y_9\!y_@Y!y_:Z!y_8\!y_H_!#=UE!wA+\!wA&]!wA@Z!wA6!s/%!#ed'Y!#hNC!wX6!#tZ+!$[}0^!t\@[!t\EZ!#j+Eh!xj/h!u{%!xj0!tx/!#x3+=!$X]%!'Rn&S:i!$#v7!sY0!uS/!$h9G!{L1!$gr9:j!$[:,:j!td%!$[:'!u>8!$+d+!$Zu&!$eb$!$%$0:iQ9=Q!$Ye=!$+`,!$YK%!$+_&!v$$6!$YHCa!|D&`!|D1!$YE&`!u3'!$$b;4!|x4b!|x@_!|x:`!|x8!'ND&S:k!|{A!'NJA!$&34!vX/!$h\;9FQ8{O3S:lQ1~Q!$h?'9IQ!$h,+S:m!ta09LQ!$g|2S:nO2S:o!~Q$2:Q:lQ:o!$Sl%!$WN1!$h&G!zS0!$g`9Q9TQ:W!$W&01O1S:pQ!$V{':p!$V{0:p!$V{-95!$Vi9`!$Vi-Q!$Vd'!xH$Q!$VZ$pB!$VS&:mQ:nQ8|!$K4+!#i02!&s0-!&rK02Q41O4f2!s7'!s2$!sI4!s6%W!sM/O4O4!&rt`!&qJ$RO2S:qQ2L!s7'VO2S:r!%`X'!&qTA!t0?:rQ2[Q:q!sr36HO8!$O2M!$O+,5CQ20f1f2O2f4!z=+!#kA0!$O+$5f!'&k&9\Q!|h$!}>,af1fNO5!#kf$pB0!}$+f:f1Q!$X0$j!$X0-!tU$!$X%,!$3Q~!$3Q~!$3QN!$1lQ3l!$1lU!s/$]f0O1n2002126!u1%2!u:$!s'$i2^2b!u9%^!s+$6i2_2K!y6%_i2`2K!}\%`!uw+0!vE9i2a3K26!s3$a!vL7!sS1b3K1!vy%b!sSEc2K!sR%c!sREd3K1!u%%d!$]PDe3K1!%{[$e!t$Ef3K1!v7%f!sSEg3K27!s3$g!sSEh3K!}I&h!sSEi3K!|e$12i!sSEj3K!~Q&j!v+Ek3K2!%KM$k!sSEl3K2!s3%l!tUEm3K19!s3$m!sSEn2K!sR%n!sREo2K!uU%o!sR=i2p3HK'!{E$pi2q2Lv!s2$qi2r2La!s2$ri2s1P!s1$si2t4Hlow!s~$ti2u2H!$;A$ui2v2H!%KX$vi2w2Hh!s2$wi2x3C3!tW%xi2y3C8!zn%yi2z2H!{{%zi2{3H2!uQ%{i2|2HK!s2$|i2}3!t>'}i2~3le!&i4$~i301!t2$3!uh%Ai314regs!s:$1i324FpIspB2132i333FpI!s3$3i344Fps1!s4$4i354FpF!sO%5i363FpF!s3$6i374FpS!sA%7i383FpS!s3$8o").
Qed.
End Walk.
End FXG.
