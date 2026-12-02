(* ZIB_A, arm group TABLE (       ,           ): TABLE after inflate_table(CODES) returns (+0xbd4) on the dsl ASan image.
   ret <> 0: the msg "invalid code lengths set" (+0xbd8; its shadow byte through frame 184), s6 = left from frame 400,
   mode = BAD (+0x370; the mode's shadow byte through frame 368), the head. ret = 0 (+0xc1c): have = 0 (its shadow byte
   through s6, which inflate_table keeps), the shadow bytes of nlen / ndist through the arm temps FA + 384 / 72, nlen from
   s3 = S + 148 (kept), ndist through frame 216; have = 0 <> nlen + ndist, so on to CODELENS' body +0xd64. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbA_Tab2a IbA_Tab5a.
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
(* A08 speed kit v1 (            , shared with         ): TEXT-LOCAL symexF access-goal fast path, word for word the
   replay-free         IbA_Cl1a.v hooks (its l.41-83). Profile of IbA_DistSym2a.ds_link (round p6): symexF_acc 60% of the
   sentence (250 calls, every rng fact tried with lia). The hooks try only the rng fact whose base occurs in the address. *)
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

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].

(* zlib 1.4 (                       ): the return is +0xb64. ret <> 0: the msg's shadow byte through frame 192, put
   from frame 296 into a2, the msg through frame 200, the mode's shadow byte through frame 360, left from frame 392 into
   s3, then mode = BAD at +0x2008 (the mode's cell through 368, BAD from 272) and the dispatch head (+0x364 .. +0x374:
   left back to frame 392). ret = 0 (+0xbb8): have = 0 (its shadow byte through s3, have's cell through frame 384),
   nlen's shadow byte through s4 (frame 32's value), ndist's through frame 88, nlen through frame 232, ndist through
   frame 224; ndist <> - nlen, so to +0xd68, which saves s6 = ZP in s10 (`mv s10,s6`: CODELENS' loop uses s6 as a
   temporary), and on to the loop's head +0xd6c (the back edge +0x1214 lands there). *)
(* CODELENS' body, and the CODES table's BAD message *)
Definition tab_L : Z := (addr! (AddrA.f_inflateBack + 0xd6c)).
Definition itL_C : cfg := CFG [] [] [] [tab_L] [].
Definition tab_msg_codes : Z := AddrA.d_infback____str__4.   (* "invalid code lengths set" *)

(** ret <> 0 (zlib 1.4): msg, a2 = put, s3 = left, mode = BAD, left back to frame 392, the head *)
Lemma tab_t_bad : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S ZP FN left PT ret : Z),
  getr R 9 = zw FA -> getr R 10 = zw ret -> ret <> 0 -> 0 <= ret < 2 ^ 64 ->
  0 < FA < 2 ^ 59 -> 0 < S < 2 ^ 47 -> S mod 16 = 0 -> 0 < ZP < 2 ^ 47 -> ZP mod 8 = 0 -> 0 <= left < 2 ^ 63 ->
  (S + 7176 <= FA \/ FA + 472 <= S) -> (ZP + 112 <= S \/ S + 7176 <= ZP) -> (ZP + 112 <= FA \/ FA + FN <= ZP) ->
  LayoutA.amem_rng S 7176 -> LayoutA.amem_rng ZP 112 -> LayoutA.amem_rng FA FN -> 472 <= FN ->
  cell s6a_segs M (FA + 192) 8 (shadow_of (ZP + 48)) -> cell s6a_segs M (shadow_of (ZP + 48)) 1 0 ->
  cell s6a_segs M (FA + 200) 8 (ZP + 48) ->
  cell s6a_segs M (FA + 360) 8 (shadow_of (S + 8)) -> cell s6a_segs M (shadow_of (S + 8)) 1 0 ->
  cell s6a_segs M (FA + 392) 8 left -> cell s6a_segs M (FA + 296) 8 PT ->
  cell s6a_segs M (FA + 368) 8 (S + 8) -> cell s6a_segs M (FA + 272) 8 BAD ->
  (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  (forall x : word, FA + 392 <= bv_unsigned x < FA + 400 -> M x <> None) ->
  rng RNG FA 472 -> rng RNG S 7176 -> rng RNG (S / 2 ^ 3 + 2147450880) 897 -> rng RNG ZP 112 -> rng RNG (ZP / 2 ^ 3 + 2147450880) 14 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw tab_T) M s6a_rom)
    (mkst R' (zw pcb_disp)
       (wbytes (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 tab_msg_codes)) (zw (S + 8)) (Z_to_le_bytes 4 BAD))
               (zw (FA + 392)) (Z_to_le_bytes 8 left)) s6a_rom)
    /\ getr R' 19 = zw left /\ getr R' 12 = zw PT
    /\ (forall q, reg_in q [10; 11; 12; 19]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA S ZP FN left PT ret H9 H10 Hr0 Hr HFA HS HSa HZ HZa Hlf DS DZS DZF AmS AmZ AmF HFN C184 ShZ C192
         C368 Sh8 C400 C296 C376 Cbad WZ W8 W392 FpF FpS FpSs FpZ FpZs.
  (* put's value is read as its 64-bit residue; the cell does not bound PT *)
  assert (C296m : cell s6a_segs M (FA + 296) 8 (PT mod 2 ^ 64))
    by (unfold cell in C296 |- *; rewrite Z_to_le_bytes_mod64 by lia; exact C296).
  pose proof (Z.mod_pos_bound PT (2 ^ 64) ltac:(lia)) as HPT. clear C296.
  unfold tab_T, pcb_disp, tab_msg_codes. unfold BAD in Cbad |- *.
  pose proof (shadow_of_range (ZP + 48) ltac:(lia)) as RZ. pose proof (shadow_of_range (S + 8) ltac:(lia)) as R8.
  unfold SHB in RZ, R8.
  pose proof (LayoutA.shadow_apart_or ZP 112 S 7176 (ZP + 48) AmZ AmS ltac:(lia)) as AZS.
  pose proof (LayoutA.shadow_apart_or ZP 112 FA FN (ZP + 48) AmZ AmF ltac:(lia)) as AZF.
  pose proof (LayoutA.shadow_apart_or S 7176 ZP 112 (S + 8) AmS AmZ ltac:(lia)) as ASZ.
  pose proof (LayoutA.shadow_apart_or S 7176 FA FN (S + 8) AmS AmF ltac:(lia)) as ASF.
  pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 8) AmS AmS ltac:(lia)) as ASS.
  pose proof (LayoutA.shadow_apart_or ZP 112 ZP 112 (ZP + 48) AmZ AmZ ltac:(lia)) as AZZ.
  dhide. symexF_open s6a_segs itD_C 40%nat [false; true; false; true]
    [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (ELit 0);
     RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (ELit 16209)]
    [(9, EVar 32%nat); (10, EVar 33%nat)]
    [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^60); (35%nat, 2^64); (36%nat, 2^48); (37%nat, 2^60); (38%nat, 2^63);
     (39%nat, 2^48)]
    NoRegions [FA; ret; shadow_of (ZP + 48); PT mod 2 ^ 64; ZP + 48; shadow_of (S + 8); left; S + 8] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0xb64))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  1: dU1 ltac:(try (apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact C296m | exact HPT | reflexivity]); try sh_sep; try side).
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-TBAD" G end.
  dshow. exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-TBAD" T end; fail]|].
  split; [symex_reg HR (19%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (12%bv : reg) as A; rewrite A; first [reflexivity | apply zw_mod]| fr_done Hfr].
Qed.

(** ret = 0 (zlib 1.4): have = 0, s10 = s6 (ZP), on to CODELENS' loop head *)
Lemma tab_t_ok : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S FN ZP nlen ndist : Z),
  getr R 9 = zw FA -> getr R 10 = zw 0 -> getr R 19 = zw ((S + 156) / 2 ^ 3 + 2147450880) ->
  getr R 20 = zw ((S + 148) / 2 ^ 3 + 2147450880) -> getr R 22 = zw ZP ->
  0 < FA < 2 ^ 59 -> 0 < S < 2 ^ 47 -> S mod 16 = 0 -> 0 < ZP < 2 ^ 47 -> 257 <= nlen <= 286 -> 1 <= ndist <= 30 ->
  (S + 7176 <= FA \/ FA + 472 <= S) -> LayoutA.amem_rng S 7176 -> LayoutA.amem_rng FA FN -> 472 <= FN ->
  shz0 s6a_segs M S 7176 ->
  cell s6a_segs M (FA + 384) 8 (S + 156) ->
  cell s6a_segs M (FA + 88) 8 ((S + 152) / 2 ^ 3 + 2147450880) ->
  cell s6a_segs M (FA + 232) 8 (S + 148) -> cell s6a_segs M (FA + 224) 8 (S + 152) ->
  cell s6a_segs M (S + 148) 4 nlen -> cell s6a_segs M (S + 152) 4 ndist ->
  (forall x : word, S + 156 <= bv_unsigned x < S + 160 -> M x <> None) ->
  rng RNG FA 472 -> rng RNG S 7176 -> rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw tab_T) M s6a_rom)
                (mkst R' (zw tab_L) (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 0)) s6a_rom)
    /\ getr R' 26 = zw ZP
    /\ (forall q, reg_in q [10; 11; 26]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA S FN ZP nlen ndist H9 H10 H19 H20 H22 HFA HS HSa HZ Hn Hd DS AmS AmF HFN Zs C384 C88 C232 C224 Cn Cd
    WS FpF FpS FpSs.
  unfold tab_T, tab_L.
  pose proof (shadow_of_range (S + 148) ltac:(lia)) as R132. pose proof (shadow_of_range (S + 152) ltac:(lia)) as R136.
  pose proof (shadow_of_range (S + 156) ltac:(lia)) as R140.
  rewrite shadow_of_div in R132, R136, R140. unfold SHB in R132, R136, R140.
  assert (NM : (0 - nlen) mod 2 ^ 64 = 2 ^ 64 - nlen)
    by (rewrite <- (Z.mod_add (0 - nlen) 1 (2 ^ 64)) by lia; rewrite Z.mod_small by lia; lia).
  dhide. symexF_open s6a_segs itL_C 40%nat [true; true; true; true; true]
    [RVal (ELit 0); RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat);
     RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
    [(9, EVar 32%nat); (10, ELit 0); (19, EVar 33%nat); (20, EVar 40%nat); (22, EVar 41%nat)]
    [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 2^48); (35%nat, 2^60); (36%nat, 2^48); (37%nat, 287); (38%nat, 2^48);
     (39%nat, 31); (40%nat, 2^60); (41%nat, 2^47)]
    NoRegions [FA; (S + 156) / 2 ^ 3 + 2147450880; S + 156; (S + 152) / 2 ^ 3 + 2147450880; S + 148; nlen; S + 152;
               ndist; (S + 148) / 2 ^ 3 + 2147450880; ZP] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0xb64))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  1: dU1 ltac:(try (rewrite szwrap32_small by lia; rewrite NM; lia); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_rd; try sh_sep; try side).
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-TOK" G end.
  dshow. exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-TOK" T end; fail]|].
  split; [symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.
End FXG.
