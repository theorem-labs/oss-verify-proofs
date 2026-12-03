(*                      (                               ,                 ; P2,                   ): D17b/DUAU/Tr2/J6BA/
   IbA_DistSym2a.v, the AU re-proof of the replay-REFUSED Both text of that name (never opened;       's statements file
   was cancelled at         the check is that every readable user builds unchanged against this text).
   WALKED on the AU inflateBack (                                                   md5         , fn+off keyed; AU r2 =
   the 11-15 Both build up to layout,                                ): from here (dist_B, IbA_DistSym1a, + 0x1ec8):
   - ds_term: op > 15 (not a link): + 0x2068 / + 0x207c .. + 0x2090, hold >>= here.bits, bits -= here.bits, to the
     invalid-code test ds_E (+ 0x2094); a1 = op, a2 = op & 64, a3 = here.bits;
   - ds_link: op <= 15 (a link): the UBSan checks (here.bits < 32, bits + op <= 31, the entry address's wrap and NULL
     consistency), &distcode's shadow through s6, distcode through frame 240, the mask in s11, here.val in s2, the
     link's bits dropped from s5 at once, the second-level entry at IbA_LenSym2p.ls_idx2 read whole (two u16) behind
     two shadow checks; to dist_B2 (+ 0x2070) when bits >= the two bit counts, else to dist_H2 (+ 0x1f9c, `bnez s8`).
   STATEMENTS (names, Section variables and hypothesis order, results, frame lists) are rebuilt from the readable Both
   users' call sites,                                                        IbA_DistSym7a.v (        , ds_term at
   l.263), IbA_DistSym6a.v (        , ds_link at l.125 / l.144), IbA_DistSym4a.v (        , dist_H2 / dist_B2 and the
   registers ds_loop2 takes), IbA_DistSym2b.v (        , ds_E / dist_B2 / dist_H2 / dsT_C and here32_w, which it and
   IbA_DistExt1a rewrite with and no readable text defines); the Section premises' forms from Both IbA_LenTaba.v
   (314fc14a: iba_tab_cells / iba_tab_sh) and          's AU P1 IbA_DistSym1a (ds_entry's C240 / C112S / RD / RDsh).
   PROOF METHOD from the placed ASan r2 twin                                                       (        ; its
   speed kit, symexF_open; NOT its numbers, registers or slots) and from A2's inflate() DIST arm on the same compiler,
            's AU P1 J6A/InflA_Di2a (idterm / idlink: the here_w word lemmas, idx2_plain, the UBSan null check).
   Side goals are closed one per sentence (sd,     ). Symbol plus offset only. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenFast2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_DistSym1a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_LenS1a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_Di1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_Di2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_Di3a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** the entry word's bits byte as `sll 48; srl 56` leaves it: (word mod 2 ^ 16) / 2 ^ 8 *)
Lemma here_w_lobits : forall t, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w t mod 2 ^ 16 / 2 ^ 8 = code_bits t.
Proof.
  intros t. rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di2a.here_w_bits t). pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di2a.here_w_range t) as Rh.
  set (a := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w t) in *. change (2 ^ 16) with 65536. change (2 ^ 8) with 256.
  Z.div_mod_to_equations. lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (shadow_of _), _) => rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div; symexF_acc_div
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
(* the six side assertions of symexF_open, opened WITHOUT their closing symex_auto: the goals they leave are closed
   one per sentence by sd below *)
Local Ltac sfo_sc0 := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn.
Local Ltac sfo_pins0 := cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac sfo_vb0 := cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac sfo_fb0 := cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]).
Local Ltac sfo_sok0 := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]).
Local Ltac sfo_acc0 := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.
Local Ltac symexF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.vm_eval (bv_unsigned pcw) end in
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
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.
(* the first entry's word (InflA_Di2a / InflA_Di3a's lemmas on here_w) *)
Local Ltac hwn :=
  rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di2a.here_w_op, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di2a.here_w_val, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di2a.here_w_bits;
  rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di2a.here_w_op4 by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di2a.here_w_e000 by lia;
  rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di3a.here_w_c0 by lia.
Local Ltac idx2 :=
  hwn;
  rewrite ?ls_idx2_probe by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di2a.idx2_plain by lia;
  rewrite ?zalu_sll_small by lia; rewrite ?Z.mod_small by lia.
Local Ltac ls_side TAB :=
  idx2;
  lazymatch goal with
  | |- exists bs, rdn _ _ (zw _) 2 = Some bs /\ bytes_le_to_Z bs = code_val _ =>
      apply (ctab_read_val s6a_segs _ _ _ _ _ _ TAB); lia
  | |- exists bs, rdn _ _ (zw _) 2 = Some bs /\ bytes_le_to_Z bs = _ mod 2 ^ 16 =>
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS1a.ctab_read_lo16 s6a_segs _ _ _ _ _ _ TAB); lia
  end.
Local Ltac ub_null :=
  idx2;
  lazymatch goal with
  | |- Z.lxor (if 0 <? ?d then 1 else 0) (if ?t <? 1 then 1 else 0) <> 0 =>
      destruct (Z.ltb_spec 0 d); [| lia]; destruct (Z.ltb_spec t 1); [lia|]; cbn; discriminate
  end.
Local Ltac allside TAB :=
  try idx2; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx2; symexF_acc);
  try (idx2; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS1a.here_bits_lo16; lia);
  try ub_null;
  try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
(* one side goal of the walk (the main goal, exists R' : bvmap 5 word, is left alone; the read goals are exists too) *)
Local Ltac sd TAB :=
  lazymatch goal with
  | |- @ex (bvmap _ _) _ => idtac
  | |- _ => first [ solve [symex_auto] | solve [allside TAB] | solve [symex_auto; allside TAB]
                  | match goal with |- ?G => idtac "SDLEFT" G end; fail ]
  end.
Local Ltac regq HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q; hwn;
  try (change 63 with (Z.ones 6); rewrite Z.land_ones by lia);
  first [ reflexivity
        | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di3a.here_w_bits6 by lia; f_equal; rewrite ?szwrap32_small, ?szwrap64_small by lia; lia
        | match goal with |- ?G => idtac "REGQ" r G end; fail ].

Definition ds_E : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateBack + 0x2094)).    (* the invalid-code test (`bnez a2`) *)
Definition dist_B2 : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateBack + 0x2070)). (* the second level's hit (`zext.b a1,a0`) *)
Definition dist_H2 : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateBack + 0x1f9c)). (* the second level's have test (`bnez s8`) *)
Definition dsT_C : cfg := CFG [] [] [] [ds_E] [].
Definition dsL_C : cfg := CFG [] [] [] [dist_B2; dist_H2] [].

(** the entry as the AU code holds it (IbA_DistSym1a.here32) is A2's word InflA_Di1a.here_w *)
Lemma here32_w : forall t, here32 t = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w t.
Proof. intros t. unfold here32, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w. reflexivity. Qed.

Section AtB.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S D n i hold bits : Z) (tab : Z -> Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H10 : getr R 10 = zw (here32 (tab i)).
  Hypothesis H26 : getr R 26 = zw (code_bits (tab i)).
  Hypothesis H19 : getr R 19 = zw (here32 (tab i) / 2 ^ 8).
  Hypothesis H25 : getr R 25 = zw hold.
  Hypothesis H21 : getr R 21 = zw bits.
  Hypothesis H20 : getr R 20 = zw bits.
  Hypothesis H23 : getr R 23 = zw SHB.
  Hypothesis H22 : getr R 22 = zw ((S + 128) / 2 ^ 3 + 2147450880).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HD : 0 < D.
  Hypothesis HDn : D + 4 * n <= 2 ^ 47.
  Hypothesis Hi : 0 <= i < n.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hb : code_bits (tab i) <= bits < 64.
  Hypothesis AmS : amem_rng S 7176.
  Hypothesis AmD : amem_rng D (4 * n).
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis ZD : shz0 s6a_segs M D (4 * n).
  Hypothesis TAB : cells s6a_segs M D 4 4 n tab.
  Hypothesis C240 : cell s6a_segs M (FA + 240) 8 (S + 128).
  Hypothesis C112S : cell s6a_segs M (S + 128) 8 D.
  Hypothesis Rf : rng RNG FA 504.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis RD : rng RNG D (4 * n).
  Hypothesis RDsh : rng RNG (D / 2 ^ 3 + 2147450880) ((D + 4 * n - 1) / 2 ^ 3 - D / 2 ^ 3 + 1).

  (* zext.b a1,a0; li a2,15; bltu a2,a1 (taken); mv a2,s3; j; and a3,a2,192; bnez a3 (not taken: UBSan);
     and a3,a2,63; srl s9,s9,a2; and a2,a1,64; subw s5,s5,a3; (+ 0x2094) *)
  (** op > 15 (not a link): drop here.bits from hold and bits, to the invalid-code test; a1 = op, a2 = op & 64,
      a3 = here.bits *)
  Lemma ds_term : 16 <= code_op (tab i) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw dist_B) M s6a_rom) (mkst R' (zw ds_E) M s6a_rom)
      /\ getr R' 25 = zw (hold / 2 ^ code_bits (tab i)) /\ getr R' 21 = zw (bits - code_bits (tab i))
      /\ getr R' 11 = zw (code_op (tab i)) /\ getr R' 12 = zw (Z.land (code_op (tab i)) 64)
      /\ getr R' 13 = zw (code_bits (tab i))
      /\ (forall q, reg_in q [11; 12; 13; 21; 25]%bv = false -> getr R' q = getr R q).
  Proof using All.
    intros Hop.
    pose proof (code_bits_range (tab i)) as Rcb. pose proof (code_val_range (tab i)) as Rcv.
    pose proof (code_op_range (tab i)) as Rco.
    rewrite here32_w in H10, H19.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di2a.here_w_range (tab i)) as Rhw.
    assert (Rhs : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w (tab i) / 2 ^ 8 < 2 ^ 24)
      by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    unfold dist_B, ds_E. symex_pc_lit.
    symexF s6a_segs dsT_C 30%nat [true; false] (@nil (option expr))
      [(10, EVar 32%nat); (19, EVar 33%nat); (25, EVar 34%nat); (21, EVar 35%nat)]
      [(32%nat, 2^32); (33%nat, 2^24); (34%nat, 2^64); (35%nat, 64)]
      NoRegions [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w (tab i); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w (tab i) / 2 ^ 8; hold; bits]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateBack + 0x1ec8))) M s6a_rom) R' HR Hfr Hms.
    all: try hwn.
    all: try side.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DTM" G end.
    exists R'. split; [hms Hms|].
    split; [symex_reg HR (25%bv : reg) as Q; rewrite Q;
            rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di3a.idt_srl_mod, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di3a.here_w_bits6 by lia; rewrite zalu_srl_small by lia;
            reflexivity|].
    split; [regq HR (21%bv : reg)|]. split; [regq HR (11%bv : reg)|]. split; [regq HR (12%bv : reg)|].
    split; [regq HR (13%bv : reg)|].
    fr_done Hfr.
  Qed.

  (* zext.b a1,a0; li a2,15; bltu a2,a1 (not taken); lui a1,0xe; and a1,a0,a1; bnez a1 (not taken: UBSan, here.bits
     < 32); and a2,a0,15; add a2,s10,a2; li a1,31; bltu a1,a2 (not taken: UBSan, bits + op <= 31); lbu [0] (the shadow
     of &distcode, through s6); beqz (taken); srl s2,a0,16 [val]; ld a1,240(s1) [S + 128]; ld a1,0(a1) [D]; li a3,-1;
     sllw a2,a3,a2; not s11,a2 [the mask]; and a2,s9,s11; srlw a2,a2,s10; add a2,a2,s2; sll a2,a2,32; srl a3,a2,30;
     add a3,a3,a1; bltu a3,a1 (not taken: no wrap); snez a4,a1; seqz a3,a3; xor a3,a4,a3; beqz a3 (not taken: the
     NULL consistency); srl a2,a2,32 [the index]; sll a0,a0,48; srl a0,a0,56 [here.bits]; subw s5,s5,a0; sll a0,a2,2;
     add a0,a1,a0; lb [0]; bnez (not taken); lb [0]; bnez (not taken); lhu a1,2(a0) [val]; lhu a0,0(a0) [op, bits];
     sll a1,a1,16; or a0,a1,a0; srl a2,a0,8; zext.b a1,a2; add a1,a1,s10; bgeu s4,a1 (hit: taken to + 0x2070; miss:
     not taken, + 0x1f9c) *)
  (** op <= 15 (a link): the second-level entry at ls_idx2, read whole (two u16) behind two shadow checks; the link's
      bits leave s5 at once (x21 = bits - here.bits); a hit goes to dist_B2, a miss to the second loop's have test
      dist_H2; a0 = the second entry by value, a2 = it >> 8, a1 = the two bit counts, s11 = the mask, s2 = here.val *)
  Lemma ds_link : forall hit : bool,
    1 <= code_op (tab i) <= 15 -> code_bits (tab i) + code_op (tab i) <= 15 -> ls_idx2 (tab i) hold < n ->
    (if hit then code_bits (tab i) + code_bits (tab (ls_idx2 (tab i) hold)) <= bits
     else bits < code_bits (tab i) + code_bits (tab (ls_idx2 (tab i) hold))) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw dist_B) M s6a_rom)
                  (mkst R' (zw (if hit then dist_B2 else dist_H2)) M s6a_rom)
      /\ getr R' 10 = zw (here32 (tab (ls_idx2 (tab i) hold)))
      /\ getr R' 12 = zw (here32 (tab (ls_idx2 (tab i) hold)) / 2 ^ 8)
      /\ getr R' 11 = zw (code_bits (tab i) + code_bits (tab (ls_idx2 (tab i) hold)))
      /\ getr R' 27 = zw (Z.ones (code_bits (tab i) + code_op (tab i)))
      /\ getr R' 18 = zw (code_val (tab i))
      /\ getr R' 21 = zw (bits - code_bits (tab i))
      /\ (forall q, reg_in q [10; 11; 12; 13; 14; 18; 21; 27]%bv = false -> getr R' q = getr R q).
  Proof using All.
    intros hit Hop Hbo Hix Ht.
    pose proof (code_bits_range (tab i)) as Rcb. pose proof (code_val_range (tab i)) as Rcv.
    pose proof (code_op_range (tab i)) as Rco.
    pose proof (ls_idx2_nonneg (tab i) hold) as I0.
    pose proof (code_bits_range (tab (ls_idx2 (tab i) hold))) as Rb2.
    pose proof (code_val_range (tab (ls_idx2 (tab i) hold))) as Rv2.
    pose proof (Z.mod_pos_bound (tab (ls_idx2 (tab i) hold)) (2 ^ 16) ltac:(lia)) as Rlo2.
    rewrite here32_w in H10, H19.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di2a.here_w_range (tab i)) as Rhw.
    assert (B128 : 0 <= (S + 128) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    unfold SHB in H23. unfold dist_B, dist_B2, dist_H2, here32. unfold ls_idx2 in *.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di2a.idx2_small hold (code_bits (tab i) + code_op (tab i)) (code_bits (tab i)) (code_val (tab i))
                  ltac:(lia) ltac:(lia) ltac:(lia)) as Hsm.
    destruct hit; symex_pc_lit.
    - symexF_open s6a_segs dsL_C 70%nat [false; false; false; true; false; false; false; false; true]
        [RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 41%nat);
         RVal (EVar 42%nat)]
        [(10, EVar 32%nat); (26, EVar 33%nat); (25, EVar 34%nat); (21, EVar 35%nat); (20, EVar 36%nat);
         (23, ELit 2147450880); (22, EVar 37%nat); (9, EVar 38%nat)]
        [(32%nat, 2^32); (33%nat, 16); (34%nat, 2^64); (35%nat, 64); (36%nat, 64); (37%nat, 2^60); (38%nat, 2^59);
         (39%nat, 2^60); (40%nat, 2^48); (41%nat, 2^16); (42%nat, 2^16)]
        NoRegions [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w (tab i); code_bits (tab i); hold; bits; bits; (S + 128) / 2 ^ 3 + 2147450880; FA;
                   S + 128; D;
                   code_val (tab (code_val (tab i) + Z.shiftr (BITSv hold (code_bits (tab i) + code_op (tab i))) (code_bits (tab i))));
                   tab (code_val (tab i) + Z.shiftr (BITSv hold (code_bits (tab i) + code_op (tab i))) (code_bits (tab i))) mod 2 ^ 16]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateBack + 0x1ec8))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc0. 5: sfo_sok0. 4: sfo_fb0. 3: sfo_vb0. 2: sfo_pins0. 1: sfo_sc0.
      1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB.
      1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB.
      1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB.
      1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB.
      1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB.
      1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB.
      1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB.
      1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB.
      all: lazymatch goal with |- @ex (bvmap _ _) _ => idtac | |- ?G => idtac "LEFT-DLKH" G end.
      exists R'. split; [hms Hms|].
      split; [symex_reg HR (10%bv : reg) as Q; rewrite Q; reflexivity|].
      split; [symex_reg HR (12%bv : reg) as Q; rewrite Q; reflexivity|].
      split; [symex_reg HR (11%bv : reg) as Q; rewrite Q; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS1a.here_bits_lo16; f_equal; lia|].
      split; [symex_reg HR (27%bv : reg) as Q; rewrite Q; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di2a.here_w_op4 by lia;
              rewrite ls_mask_reg by lia; reflexivity|].
      split; [symex_reg HR (18%bv : reg) as Q; rewrite Q; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di2a.here_w_val; reflexivity|].
      split; [symex_reg HR (21%bv : reg) as Q; rewrite Q; rewrite here_w_lobits; f_equal;
              rewrite szwrap32_small by lia; lia|].
      fr_done Hfr.
    - symexF_open s6a_segs dsL_C 70%nat [false; false; false; true; false; false; false; false; false]
        [RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 41%nat);
         RVal (EVar 42%nat)]
        [(10, EVar 32%nat); (26, EVar 33%nat); (25, EVar 34%nat); (21, EVar 35%nat); (20, EVar 36%nat);
         (23, ELit 2147450880); (22, EVar 37%nat); (9, EVar 38%nat)]
        [(32%nat, 2^32); (33%nat, 16); (34%nat, 2^64); (35%nat, 64); (36%nat, 64); (37%nat, 2^60); (38%nat, 2^59);
         (39%nat, 2^60); (40%nat, 2^48); (41%nat, 2^16); (42%nat, 2^16)]
        NoRegions [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w (tab i); code_bits (tab i); hold; bits; bits; (S + 128) / 2 ^ 3 + 2147450880; FA;
                   S + 128; D;
                   code_val (tab (code_val (tab i) + Z.shiftr (BITSv hold (code_bits (tab i) + code_op (tab i))) (code_bits (tab i))));
                   tab (code_val (tab i) + Z.shiftr (BITSv hold (code_bits (tab i) + code_op (tab i))) (code_bits (tab i))) mod 2 ^ 16]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateBack + 0x1ec8))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc0. 5: sfo_sok0. 4: sfo_fb0. 3: sfo_vb0. 2: sfo_pins0. 1: sfo_sc0.
      1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB.
      1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB.
      1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB.
      1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB.
      1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB.
      1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB.
      1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB.
      1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB. 1: sd TAB.
      all: lazymatch goal with |- @ex (bvmap _ _) _ => idtac | |- ?G => idtac "LEFT-DLKM" G end.
      exists R'. split; [hms Hms|].
      split; [symex_reg HR (10%bv : reg) as Q; rewrite Q; reflexivity|].
      split; [symex_reg HR (12%bv : reg) as Q; rewrite Q; reflexivity|].
      split; [symex_reg HR (11%bv : reg) as Q; rewrite Q; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS1a.here_bits_lo16; f_equal; lia|].
      split; [symex_reg HR (27%bv : reg) as Q; rewrite Q; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di2a.here_w_op4 by lia;
              rewrite ls_mask_reg by lia; reflexivity|].
      split; [symex_reg HR (18%bv : reg) as Q; rewrite Q; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di2a.here_w_val; reflexivity|].
      split; [symex_reg HR (21%bv : reg) as Q; rewrite Q; rewrite here_w_lobits; f_equal;
              rewrite szwrap32_small by lia; lia|].
      fr_done Hfr.
  Qed.
End AtB.
End FXG.
