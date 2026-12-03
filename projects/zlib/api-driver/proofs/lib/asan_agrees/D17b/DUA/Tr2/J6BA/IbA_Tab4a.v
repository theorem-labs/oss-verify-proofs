(* reloc14 2bb4be11c3328932c721bdcd56539cba *)
(* ZIB_A, arm group TABLE (       ,           ): TABLE's order loop body on the dsl ASan image (+0x670, bits >= 3): have
   from S + 156 (its shadow byte through s6), have + 1 stored, order[have] from infback.c's table (its shadow byte; the
   table's last granule is partial, so the slow path's `blt` with the entry's second byte), lens[order[have]] = BITS(3)
   (its shadow byte in the state block), ncode from S + 144 (its shadow byte through s3), DROPBITS(3), a2 = &codes from
   frame 384; back to the head +0x618 (have + 1 < ncode) or on to the zero fill +0xa88. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbA_Tab2a IbA_Tab3a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*           A08 speed (    (1) text-local lia; every Section lemma has Proof using, About SAME as the base edition):
   lia first over the goal-relevant facts only (LiaTuning's UNGUARDED prune, rv4_ids false), the whole-context lia
   after it. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import LiaTuning.
Local Ltac prune_rel_ug := ltac2:(Ltac2.Control.enter (fun _ => Ltac2.Std.clear
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.LiaTuning.rv4_ids Ltac2.Init.false (Ltac2.Control.hyps ())))).
Local Ltac rlia := prune_rel_ug; zify_noeuclid_nosat; Z.euclidean_division_equations_cleanup; xlia zchecker.
Local Ltac lia ::= first [ rlia | (Zify.zify; xlia zchecker) ].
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
(*           A08 speed (     step 2,     (2)): the context's case splits (disjunctions, <> facts, conjunctions
   holding one) are hidden in `id` before a walk, so lia runs without them; dstg retries a closer with ONE of them
   shown, then with all shown. Proof only (change, no new terms). *)
Local Ltac has_dn P :=
  lazymatch P with
  | _ \/ _ => idtac
  | ~ _ => idtac
  | ?A /\ ?B => first [ has_dn A | has_dn B ]
  end.
Local Ltac dhide := repeat match goal with H : ?P |- _ => has_dn P; change (id P) in H end.
Local Ltac dshow := repeat match goal with H : id ?P |- _ => change P in H end.
Local Ltac dstg tac :=
  first [ solve [ tac ]
        | match goal with H : id ?P |- _ => change P in H; solve [ tac ] end
        | solve [ dshow; tac ] ].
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

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
(* symexF's fast path for the TABLE walks: try only the rng facts whose base occurs in the address; symex's raw
   BITSv form (zaluw) is left for the walk's idx pass and its second symexF_acc *)
(*           A08 speed (    (2)): E1/SymEx2F.symexF_acc_div, text-local. Fast form first: only an rng fact whose base
   P occurs in the shadow address X / 2 ^ 3 + c, and its division side goal over the goal-relevant facts (LiaTuning's
   unguarded prune) before the whole context; then the original tactic word for word (acc_div_orig). *)
Local Ltac acc_div_orig :=
  lazymatch goal with
  | |- acc_in ?RNG (_, ?n) =>
      match goal with
      | H : rng RNG (?P / 2 ^ 3 + ?c) ?len |- _ =>
          eapply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len _ n);
            [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
      end
  end.
Local Ltac acc_div_fast :=
  lazymatch goal with
  | |- acc_in ?RNG (zw (?X / 2 ^ 3 + _), ?n) =>
      match goal with
      | H : rng RNG (?P / 2 ^ 3 + ?c) ?len |- _ =>
          lazymatch X with context [P] => idtac end;
          eapply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len _ n);
            [exact H | reflexivity | lia
            | first [ solve [ prune_rel_ug; Z.div_mod_to_equations; lia ] | Z.div_mod_to_equations; lia ] ]
      end
  end.
Local Ltac symexF_acc_div ::= first [ acc_div_fast | acc_div_orig ].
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

Definition itBX_C : cfg := CFG [] [] [] [tab_O; tab_X] [].

Section Body.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S hold bits hv nc FN : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H18 : getr R 18 = zw bits.
  Hypothesis H19 : getr R 24 = zw ((S + 144) / 2 ^ 3 + 2147450880).
  (* zlib 1.4 (                       ): &ncode and &have are read from frames 376 / 384 in the trip (+ 0x64c,
     + 0x6a4), not kept in a0 / a2 (1.3.1's H20 / H27) *)
  Hypothesis C376 : cell s6a_segs M (FA + 376) 8 (S + 144).
  Hypothesis H22 : getr R 19 = zw ((S + 156) / 2 ^ 3 + 2147450880).
  Hypothesis H24 : getr R 25 = zw SHB.
  Hypothesis H25 : getr R 26 = zw IB_ORDER.
  Hypothesis H26 : getr R 27 = zw hold.
  Hypothesis C384h : cell s6a_segs M (FA + 384) 8 (S + 156).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HSi : AddrA.img_hi <= S.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hb : 3 <= bits < 64.
  Hypothesis Hhv : 0 <= hv < 19.
  Hypothesis Hnc : 0 <= nc <= 19.
  Hypothesis DS : S + 7176 <= FA \/ FA + 472 <= S.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA FN.
  Hypothesis HFN : 472 <= FN.
  Hypothesis AmO : LayoutA.amem_rng IB_ORDER 38.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis Zo : shz s6a_segs M IB_ORDER 38.
  Hypothesis RC : roda_clear M.
  Hypothesis Chv : cell s6a_segs M (S + 156) 4 hv.
  Hypothesis Cnc : cell s6a_segs M (S + 144) 4 nc.
  Hypothesis C440 : cell s6a_segs M (FA + 440) 8 (S + 168).
  Hypothesis C384 : cell s6a_segs M (FA + 80) 8 (S + 1384).
  Hypothesis WS : forall x : word, S + 156 <= bv_unsigned x < S + 160 -> M x <> None.
  Hypothesis WL : forall x : word, S + 168 <= bv_unsigned x < S + 206 -> M x <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 472.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpO : rng RNG AddrA.d_inflateBack__order 38.
  Hypothesis FpOs : rng RNG (AddrA.d_inflateBack__order / 2 ^ 3 + 2147450880) 5.

  (* symex's form of order[hv]'s shadow address: (IB_ORDER + 2 hv) / 8 = (hv + IB_ORDER / 2) / 4 *)
  Lemma order_q4 : (hv + addr! (AddrA.d_inflateBack__order / 2)) / 2 ^ 2 = (IB_ORDER + 2 * hv) / 2 ^ 3.
  Proof using S hold hv Hh Hhv.
    unfold IB_ORDER. change (2 ^ 2) with 4. change (2 ^ 3) with 8.
    replace (AddrA.d_inflateBack__order + 2 * hv) with ((hv + addr! (AddrA.d_inflateBack__order / 2)) * 2) by lia.
    replace 8 with (2 * 4) by reflexivity. rewrite <- Z.div_div by lia. rewrite Z.div_mul by lia. reflexivity.
  Qed.

  (* symexF: order[hv]'s shadow byte comes in symex's / 4 form; the / 8 form is the one FpOs covers *)
  Local Ltac symexF_acc_hook ::=
    lazymatch goal with
    | |- acc_in _ (zw ((hv + ?c) / 2 ^ 2 + 2147450880), _) =>
        let oh := eval vm_compute in (AddrA.d_inflateBack__order / 2) in constr_eq c oh; rewrite order_q4; unfold IB_ORDER; symexF_acc_div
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
(*           A08 speed (     per-goal sentences): the six sfo_* side assertions OPENED only (the same tactics as
   sfo_* without their closers), then ONE side goal per sentence (`1: dU1 ...`): acc goals by symexF_acc, the others
   by sfo_*'s closers (symex_auto; sfo_sok's two lia splits; sfo_fb's intros branch), then the walk's own sweep
   tactic, each through dstg (hidden first, then one fact shown, then all shown). *)
Local Ltac sfo_sc_o := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn.
Local Ltac sfo_pins_o := cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac sfo_vb_o := cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac sfo_fb_o := cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac sfo_sok_o := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end.
Local Ltac sfo_acc_o := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.
Local Ltac dU1 tac :=
  lazymatch goal with
  | |- exists (_ : bvmap 5 word), _ => idtac
  | |- acc_in _ _ => dstg ltac:(first [ solve [ symexF_acc ] | solve [ tac ] ])
  | |- _ => dstg ltac:(first [ solve [ symex_auto ]
                            | solve [ try (split; [lia|]); try (split; [lia|]); symex_auto ]
                            | solve [ intros; symex_cbn; solve [ auto | split; auto | lia ] ]
                            | solve [ tac ] ])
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

  Local Ltac pre :=
    dhide; unfold SHB in H24;
    pose proof (shadow_of_range (S + 144) ltac:(lia)) as R128; pose proof (shadow_of_range (S + 156) ltac:(lia)) as R140;
    pose proof (shadow_of_range (IB_ORDER + 2 * hv) ltac:(unfold IB_ORDER; lia)) as RO;
    pose proof (shadow_of_range (S + 168 + arr_get order_a hv * 2 ^ 1) ltac:(pose proof (ib_order_range hv Hhv); lia)) as RL;
    rewrite shadow_of_div in R128, R140, RO, RL; unfold SHB in R128, R140, RO, RL;
    pose proof (ib_order_range hv Hhv) as Hov;
    pose proof (iborder_gran hv Hhv) as (G1 & G2);
    pose proof order_q4 as OE.

  Local Ltac order_rd Rk' :=
    match goal with
    | |- exists bs, rdn _ _ (zw (?a / 2 ^ 2 + 2147450880)) 1 = Some bs /\ _ = _ =>
        replace (a / 2 ^ 2) with ((IB_ORDER + 2 * hv) / 2 ^ 3)
          by ((let oh := eval vm_compute in (AddrA.d_inflateBack__order / 2) in replace a with (hv + oh) by lia); symmetry; exact order_q4); exact Rk'
    | |- exists bs, rdn _ _ (zw ?a) 2 = Some bs /\ _ = _ =>
        apply (ib_order_read M a hv _ RC); [lia | unfold IB_ORDER; lia | reflexivity]
    end.

  (* a separation goal on order[hv]'s shadow byte (symex's / 4 form), or with the `+ 1` unfolded *)
  Local Ltac shq :=
    match goal with
    | |- context [(hv + ?c) / 2 ^ 2] => let oh := eval vm_compute in (AddrA.d_inflateBack__order / 2) in constr_eq c oh; rewrite order_q4; sh_sep
    | |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
        replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia; sh_sep
    end.

  (* the shadow byte of order[hv]'s granule, at both bytes' common shadow address *)
  Lemma order_shadow : exists k, 0 <= k < 8 /\ (k = 0 \/ (IB_ORDER + 2 * hv) mod 2 ^ 3 + 1 < k)
    /\ exists bs, rdn s6a_segs M (zw ((IB_ORDER + 2 * hv) / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = k.
  Proof using M S hold hv HS Hh Hhv Zo.
    pose proof (iborder_gran hv Hhv) as (G1 & G2).
    destruct (sh_byte s6a_segs M IB_ORDER 38 (IB_ORDER + 2 * hv + 1) Zo ltac:(unfold IB_ORDER; lia) ltac:(lia)
                ltac:(unfold IB_ORDER; lia) ltac:(lia)) as (k & Hk & Hok & Rk).
    exists k. split; [exact Hk|]. split.
    - destruct Hok as [H0|(_ & H1)]; [left; exact H0| right]. change (2 ^ 3) with 8 in G2 |- *. lia.
    - rewrite <- G1. exact Rk.
  Qed.

  Lemma tab_ob_loop : hv + 1 < nc ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw tab_OB) M s6a_rom)
                  (mkst R' (zw tab_O)
                        (wbytes (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (hv + 1)))
                                (zw (S + 168 + arr_get order_a hv * 2 ^ 1)) (Z_to_le_bytes 2 (hold mod 2 ^ 3))) s6a_rom)
      /\ getr R' 27 = zw (hold / 2 ^ 3) /\ getr R' 18 = zw (bits - 3) /\ getr R' 11 = zw (hv + 1)
      /\ (forall q, reg_in q [10; 11; 12; 13; 18; 27]%bv = false -> getr R' q = getr R q).
  Proof using fx M R FA S hold bits hv nc H9 H18 H19 C376 H22 H24 H25 H26 C384h HFA HS HSa HSi Hh Hb Hhv Hnc DS AmS AmO Zs Zo RC Chv Cnc C440 WS WL RNG FpF FpS FpSs FpO FpOs.
    intros Hlt. pre. unfold tab_OB, tab_O.
    destruct order_shadow as (k & Hk & Hok & Rk').
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - dhide. symexF_open s6a_segs itBX_C 60%nat [false; false; false; false; true]
        [RVal (ELit 0); RVal (EVar 43%nat); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 39%nat)]
        [(9, EVar 32%nat); (18, EVar 33%nat); (24, EVar 34%nat); (19, EVar 41%nat);
         (25, ELit 2147450880); (26, ELit AddrA.d_inflateBack__order); (27, EVar 42%nat)]
        [(32%nat, 2^59); (33%nat, 64); (34%nat, 2^60); (35%nat, 2^48); (36%nat, 19); (37%nat, 19); (38%nat, 2^48);
         (39%nat, 20); (40%nat, 2^48); (41%nat, 2^60); (42%nat, 2^64); (43%nat, 2^48)]
        NoRegions [FA; bits; (S + 144) / 2 ^ 3 + 2147450880; S + 144; hv; arr_get order_a hv; S + 168; nc; S + 1384;
                   (S + 156) / 2 ^ 3 + 2147450880; hold; S + 156] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflateBack + 0x644))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-OBL0" G end.
      dshow. exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-OBL0" T end; fail]|].
      split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G26-OBL0" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (11%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
    - destruct Hok as [Hk00 | Hslow]; [contradiction|].
      assert (Hslow' : (hv * 2 ^ 1 + AddrA.d_inflateBack__order) mod 2 ^ 3 + 1 < k)
        by (replace (hv * 2 ^ 1 + AddrA.d_inflateBack__order) with (IB_ORDER + 2 * hv) by (unfold IB_ORDER; lia); exact Hslow).
      dhide. symexF_open s6a_segs itBX_C 60%nat [false; true; true; false; false; true]
        [RVal (ELit 0); RVal (EVar 43%nat); RVal (EVar 36%nat); RVal (EVar 44%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 39%nat)]
        [(9, EVar 32%nat); (18, EVar 33%nat); (24, EVar 34%nat); (19, EVar 41%nat);
         (25, ELit 2147450880); (26, ELit AddrA.d_inflateBack__order); (27, EVar 42%nat)]
        [(32%nat, 2^59); (33%nat, 64); (34%nat, 2^60); (35%nat, 2^48); (36%nat, 19); (37%nat, 19); (38%nat, 2^48);
         (39%nat, 20); (40%nat, 2^48); (41%nat, 2^60); (42%nat, 2^64); (43%nat, 2^48); (44%nat, 8)]
        NoRegions [FA; bits; (S + 144) / 2 ^ 3 + 2147450880; S + 144; hv; arr_get order_a hv; S + 168; nc; S + 1384;
                   (S + 156) / 2 ^ 3 + 2147450880; hold; S + 156; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflateBack + 0x644))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-OBL1" G end.
      dshow. exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-OBL1" T end; fail]|].
      split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G26-OBL1" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (11%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
  Qed.

  (** the last trip (have + 1 >= ncode): the same body, on to the zero fill *)
  Lemma tab_ob_exit : nc <= hv + 1 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw tab_OB) M s6a_rom)
                  (mkst R' (zw tab_X)
                        (wbytes (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (hv + 1)))
                                (zw (S + 168 + arr_get order_a hv * 2 ^ 1)) (Z_to_le_bytes 2 (hold mod 2 ^ 3))) s6a_rom)
      /\ getr R' 27 = zw (hold / 2 ^ 3) /\ getr R' 18 = zw (bits - 3) /\ getr R' 11 = zw (hv + 1)
      /\ (forall q, reg_in q [10; 11; 12; 13; 18; 27]%bv = false -> getr R' q = getr R q).
  Proof using fx M R FA S hold bits hv nc H9 H18 H19 C376 H22 H24 H25 H26 C384h HFA HS HSa HSi Hh Hb Hhv Hnc DS AmS AmO Zs Zo RC Chv Cnc C440 WS WL RNG FpF FpS FpSs FpO FpOs.
    intros Hge. pre. unfold tab_OB, tab_X.
    destruct order_shadow as (k & Hk & Hok & Rk').
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - dhide. symexF_open s6a_segs itBX_C 60%nat [false; false; false; false; false]
        [RVal (ELit 0); RVal (EVar 43%nat); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 39%nat)]
        [(9, EVar 32%nat); (18, EVar 33%nat); (24, EVar 34%nat); (19, EVar 41%nat);
         (25, ELit 2147450880); (26, ELit AddrA.d_inflateBack__order); (27, EVar 42%nat)]
        [(32%nat, 2^59); (33%nat, 64); (34%nat, 2^60); (35%nat, 2^48); (36%nat, 19); (37%nat, 19); (38%nat, 2^48);
         (39%nat, 20); (40%nat, 2^48); (41%nat, 2^60); (42%nat, 2^64); (43%nat, 2^48)]
        NoRegions [FA; bits; (S + 144) / 2 ^ 3 + 2147450880; S + 144; hv; arr_get order_a hv; S + 168; nc; S + 1384;
                   (S + 156) / 2 ^ 3 + 2147450880; hold; S + 156] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflateBack + 0x644))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-OBX0" G end.
      dshow. exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-OBX0" T end; fail]|].
      split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G26-OBX0" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (11%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
    - destruct Hok as [Hk00 | Hslow]; [contradiction|].
      assert (Hslow' : (hv * 2 ^ 1 + AddrA.d_inflateBack__order) mod 2 ^ 3 + 1 < k)
        by (replace (hv * 2 ^ 1 + AddrA.d_inflateBack__order) with (IB_ORDER + 2 * hv) by (unfold IB_ORDER; lia); exact Hslow).
      dhide. symexF_open s6a_segs itBX_C 60%nat [false; true; true; false; false; false]
        [RVal (ELit 0); RVal (EVar 43%nat); RVal (EVar 36%nat); RVal (EVar 44%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 39%nat)]
        [(9, EVar 32%nat); (18, EVar 33%nat); (24, EVar 34%nat); (19, EVar 41%nat);
         (25, ELit 2147450880); (26, ELit AddrA.d_inflateBack__order); (27, EVar 42%nat)]
        [(32%nat, 2^59); (33%nat, 64); (34%nat, 2^60); (35%nat, 2^48); (36%nat, 19); (37%nat, 19); (38%nat, 2^48);
         (39%nat, 20); (40%nat, 2^48); (41%nat, 2^60); (42%nat, 2^64); (43%nat, 2^48); (44%nat, 8)]
        NoRegions [FA; bits; (S + 144) / 2 ^ 3 + 2147450880; S + 144; hv; arr_get order_a hv; S + 168; nc; S + 1384;
                   (S + 156) / 2 ^ 3 + 2147450880; hold; S + 156; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflateBack + 0x644))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      1: dU1 ltac:(try order_rd Rk'; try shq; try sh_rd; try sh_sep; try side).
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-OBX1" G end.
      dshow. exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-OBX1" T end; fail]|].
      split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G26-OBX1" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (11%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
  Qed.
End Body.
End FXG.
