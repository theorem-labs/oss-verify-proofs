(* ZIB_A, arm group TABLE (       ,           ): the ASan twin of               / Cl8p: CODELENS' end and the two tables
   on the dsl ASan image. The end (+0xc60): mode (its shadow byte through frame 368) is not BAD; s6 = left and a2 =
   &codes from the frame; lens[256] (frame 16, its shadow byte) = 0 is "invalid code -- missing end-of-block" (+0x1344,
   then mode = BAD at +0x370 and the head); else next = lencode = codes, lenbits = 9 (each shadow byte through the arm
   temps FA + 0 / 344 / 336), inflate_table(LENS, lens, nlen, &next, &lenbits, work) at +0xd1c (ra +0xd20). A refusal is
   "invalid literal/lengths set" (+0xd24); else (+0x138c) distcode = next, distbits = 6, inflate_table(DISTS, lens + nlen,
   ndist, &next, &distbits, work) at +0x1428 (ra +0x142c); a refusal is "invalid distances set" (+0x1430); else mode =
   LEN (+0x14c4), s9 = (S + 108) >> 3 from the arm temp FA + 344, and on into LEN's arm +0x14e8.
   zlib 1.4 (                       ), re-walked on                                     from cl_E = +0xc10 (after
   mode's shadow test at +0xc00) mode is read through frame 368 and left / put / in() are loaded into s3 / a2 / s10
   (frames 392 / 296 / 400) before the test against BAD; lens[256]'s address comes from frame 8. s8 = &codes (stored to
   next and lencode), s4 = nlen's shadow address. The three BAD ends run mode = BAD at +0x2008 and the dispatch head
   (+0x364 .. +0x374), which stores left back to frame 392. LENS returns to +0xcc4; DISTS (+0x1378: distcode from
   frame 168, distbits from frame 120) returns to +0x1418; DISTS accepted stores mode = LEN (BAD - 9), reloads s4 from
   frame 240 and reaches LEN's arm +0x14d4. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbA_Tab2a IbA_Cl2a.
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
Local Ltac refold :=
  try (match goal with |- context [?x mod 2 ^ 64 / 2 ^ 3] => rewrite (Z.mod_small x (2 ^ 64)) by lia end);
  try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
         replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end).

(* the tables' returns, LEN's arm, and the messages *)
Definition tab_LR : Z := (addr! (AddrA.f_inflateBack + 0xcc4)).
Definition tab_DR : Z := (addr! (AddrA.f_inflateBack + 0x1418)).
Definition itTab_C : cfg := CFG [] [] [] [AddrA.f_inflate_table] [].
Definition itLen_C : cfg := CFG [] [] [] [pcb_arm LEN] [].
Definition tab_msg_eob : Z := AddrA.d_infback____str__6.     (* "invalid code -- missing end-of-block" *)
Definition tab_msg_lens : Z := AddrA.d_infback____str__7.    (* "invalid literal/lengths set" *)
Definition tab_msg_dists : Z := AddrA.d_infback____str__8.   (* "invalid distances set" *)

Section T.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ZP FN left PT : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 25 = zw SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis HZa : ZP mod 8 = 0.
  Hypothesis Hlf : 0 <= left < 2 ^ 63.
  Hypothesis DS : S + 7176 <= FA \/ FA + 472 <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + FN <= ZP.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis AmF : LayoutA.amem_rng FA FN.
  Hypothesis HFN : 472 <= FN.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis C184 : cell s6a_segs M (FA + 192) 8 (shadow_of (ZP + 48)).
  Hypothesis ShZ : cell s6a_segs M (shadow_of (ZP + 48)) 1 0.
  Hypothesis C192 : cell s6a_segs M (FA + 200) 8 (ZP + 48).
  Hypothesis C368 : cell s6a_segs M (FA + 360) 8 (shadow_of (S + 8)).
  Hypothesis Sh8 : cell s6a_segs M (shadow_of (S + 8)) 1 0.
  Hypothesis C376 : cell s6a_segs M (FA + 368) 8 (S + 8).
  Hypothesis Cbad : cell s6a_segs M (FA + 272) 8 BAD.
  Hypothesis C392 : cell s6a_segs M (FA + 392) 8 left.
  Hypothesis C296 : cell s6a_segs M (FA + 296) 8 PT.
  Hypothesis C400 : cell s6a_segs M (FA + 400) 8 AddrA.f_ib_in.
  Hypothesis WZ : forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None.
  Hypothesis W8 : forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None.
  Hypothesis W392 : forall x : word, FA + 392 <= bv_unsigned x < FA + 400 -> M x <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 472.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpZ : rng RNG ZP 112.
  Hypothesis FpZs : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Local Ltac pre :=
    dhide; unfold SHB in H25; unfold BAD in Cbad |- *; unfold pcb_disp;
    pose proof (shadow_of_range (ZP + 48) ltac:(lia)) as RZ; pose proof (shadow_of_range (S + 8) ltac:(lia)) as R8;
    unfold SHB in RZ, R8;
    pose proof (LayoutA.shadow_apart_or ZP 112 S 7176 (ZP + 48) AmZ AmS ltac:(lia)) as AZS;
    pose proof (LayoutA.shadow_apart_or ZP 112 FA FN (ZP + 48) AmZ AmF ltac:(lia)) as AZF;
    pose proof (LayoutA.shadow_apart_or S 7176 ZP 112 (S + 8) AmS AmZ ltac:(lia)) as ASZ;
    pose proof (LayoutA.shadow_apart_or S 7176 FA FN (S + 8) AmS AmF ltac:(lia)) as ASF;
    pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 8) AmS AmS ltac:(lia)) as ASS;
    pose proof (LayoutA.shadow_apart_or ZP 112 ZP 112 (ZP + 48) AmZ AmZ ltac:(lia)) as AZZ;
    assert (C296m : cell s6a_segs M (FA + 296) 8 (PT mod 2 ^ 64))
      by (unfold cell in C296 |- *; rewrite Z_to_le_bytes_mod64 by lia; exact C296);
    pose proof (Z.mod_pos_bound PT (2 ^ 64) ltac:(lia)) as HPT; dhide.

  Local Ltac ptread :=
    match goal with
    | Hc : cell s6a_segs M (FA + 296) 8 (PT mod 2 ^ 64), Hb : 0 <= PT mod 2 ^ 64 < 2 ^ 64 |- _ =>
        apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact Hc | exact Hb | reflexivity]
    end.
  Local Ltac tw := dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).   (*           A08 speed: one side goal *)

  (** the end with lens[256] = 0 *)
  Lemma tab_e_eob : forall md, 0 <= md < 2 ^ 31 -> md <> 16209 ->
    cell s6a_segs M (S + 8) 4 md -> cell s6a_segs M (FA + 8) 8 (S + 680) -> cell s6a_segs M (S + 680) 2 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw cl_E) M s6a_rom)
      (mkst R' (zw pcb_disp)
         (wbytes (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 tab_msg_eob)) (zw (S + 8)) (Z_to_le_bytes 4 BAD))
                 (zw (FA + 392)) (Z_to_le_bytes 8 left)) s6a_rom)
      /\ getr R' 19 = zw left /\ getr R' 12 = zw PT /\ getr R' 26 = zw AddrA.f_ib_in
      /\ (forall q, reg_in q [10; 11; 12; 19; 26]%bv = false -> getr R' q = getr R q).
  Proof using fx M R FA S ZP FN left PT H9 H25 HFA HS HSa HZ HZa Hlf DS DZS DZF AmS AmZ AmF HFN Zs C184 ShZ C192 C368 Sh8 C376 Cbad C392 C296 C400 WZ W8 W392 RNG FpF FpS FpSs FpZ FpZs.
    intros md Hmd Hne Cmd C16 C664. pre. unfold cl_E, tab_msg_eob.
    pose proof (shadow_of_range (S + 680) ltac:(lia)) as R664. rewrite shadow_of_div in R664. unfold SHB in R664.
    symexF_open s6a_segs itD_C 60%nat [false; true; true; true; true; true]
      [RVal (EVar 33%nat); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat);
       RVal (EVar 38%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat);
       RVal (EVar 41%nat); RVal (ELit 0); RVal (ELit 16209)]
      [(9, EVar 32%nat); (25, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^31); (35%nat, 2^63); (36%nat, 2^64); (37%nat, 2^48); (38%nat, 2^48);
       (39%nat, 2^60); (40%nat, 2^48); (41%nat, 2^60)]
      NoRegions [FA; S + 8; md; left; PT mod 2 ^ 64; AddrA.f_ib_in; S + 680; shadow_of (ZP + 48); ZP + 48;
                 shadow_of (S + 8)] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0xc10))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-EOB" G end.
    dshow. exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-EOB" T end; fail]|].
    split; [symex_reg HR (19%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; first [reflexivity | apply zw_mod]|].
    split; [symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
  Qed.

  (** the end with lens[256] <> 0: next = lencode = codes (s8), lenbits = 9, inflate_table(LENS, ..) *)
  Lemma tab_e_lens : forall md l256 nl, 0 <= md < 2 ^ 31 -> md <> 16209 -> 0 < l256 < 65536 -> 257 <= nl <= 286 ->
    getr R 24 = zw (S + 1384) -> getr R 20 = zw ((S + 148) / 2 ^ 3 + 2147450880) ->
    cell s6a_segs M (S + 8) 4 md -> cell s6a_segs M (FA + 8) 8 (S + 680) -> cell s6a_segs M (S + 680) 2 l256 ->
    cell s6a_segs M (FA + 0) 8 ((S + 160) / 2 ^ 3 + 2147450880) -> cell s6a_segs M (FA + 424) 8 (S + 120) ->
    cell s6a_segs M (FA + 128) 8 (S + 160) -> cell s6a_segs M (FA + 344) 8 ((S + 120) / 2 ^ 3 + 2147450880) ->
    cell s6a_segs M (FA + 336) 8 ((S + 136) / 2 ^ 3 + 2147450880) -> cell s6a_segs M (FA + 408) 8 (S + 136) ->
    cell s6a_segs M (FA + 232) 8 (S + 148) -> cell s6a_segs M (S + 148) 4 nl ->
    cell s6a_segs M (FA + 440) 8 (S + 168) -> cell s6a_segs M (FA + 56) 8 (S + 808) ->
    (forall x : word, S + 120 <= bv_unsigned x < S + 168 -> M x <> None) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw cl_E) M s6a_rom)
      (mkst R' (zw AddrA.f_inflate_table)
         (wbytes (wbytes (wbytes M (zw (S + 160)) (Z_to_le_bytes 8 (S + 1384))) (zw (S + 120)) (Z_to_le_bytes 8 (S + 1384)))
                 (zw (S + 136)) (Z_to_le_bytes 4 9)) s6a_rom)
      /\ getr R' 19 = zw left /\ getr R' 10 = zw 1 /\ getr R' 11 = zw (S + 168) /\ getr R' 12 = zw nl
      /\ getr R' 13 = zw (S + 160) /\ getr R' 14 = zw (S + 136) /\ getr R' 15 = zw (S + 808) /\ getr R' 1 = zw tab_LR
      /\ getr R' 26 = zw AddrA.f_ib_in
      /\ (forall q, reg_in q [1; 10; 11; 12; 13; 14; 15; 19; 26]%bv = false -> getr R' q = getr R q).
  Proof using fx M R FA S ZP FN left PT H9 H25 HFA HS HSa HZ Hlf DS DZS DZF AmS AmZ AmF HFN Zs C376 C392 C296 C400 RNG FpF FpS FpSs.
    intros md l256 nl Hmd Hne Hl Hnl H24 H20 Cmd C16 C664 C8 C424 C120 C344 C336 C408 C232 Cnl C440 C48 WS. pre.
    rewrite (Z.add_0_r FA) in C8.
    unfold cl_E, tab_LR.
    pose proof (shadow_of_range (S + 680) ltac:(lia)) as R664. pose proof (shadow_of_range (S + 160) ltac:(lia)) as R144.
    pose proof (shadow_of_range (S + 120) ltac:(lia)) as R104. pose proof (shadow_of_range (S + 136) ltac:(lia)) as R120.
    pose proof (shadow_of_range (S + 148) ltac:(lia)) as R132.
    rewrite shadow_of_div in R664, R144, R104, R120, R132. unfold SHB in R664, R144, R104, R120, R132.
    symexF_open s6a_segs itTab_C 80%nat [false; true; false; true; true; true; true]
      [RVal (EVar 33%nat); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat);
       RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (ELit 0); RVal (EVar 41%nat);
       RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (ELit 0); RVal (EVar 44%nat); RVal (ELit 0); RVal (EVar 45%nat);
       RVal (ELit 0); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat)]
      [(9, EVar 32%nat); (25, ELit 2147450880); (24, EVar 50%nat); (20, EVar 51%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^31); (35%nat, 2^63); (36%nat, 2^64); (37%nat, 2^48); (38%nat, 2^48);
       (39%nat, 65536); (40%nat, 2^60); (41%nat, 2^48); (42%nat, 2^48); (43%nat, 2^60); (44%nat, 2^60); (45%nat, 2^48);
       (46%nat, 2^48); (47%nat, 287); (48%nat, 2^48); (49%nat, 2^48); (50%nat, 2^48); (51%nat, 2^60)]
      NoRegions [FA; S + 8; md; left; PT mod 2 ^ 64; AddrA.f_ib_in; S + 680; l256; (S + 160) / 2 ^ 3 + 2147450880;
                 S + 120; S + 160; (S + 120) / 2 ^ 3 + 2147450880; (S + 136) / 2 ^ 3 + 2147450880; S + 136;
                 S + 148; nl; S + 168; S + 808; S + 1384; (S + 148) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0xc10))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-ELENS" G end.
    dshow. exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-ELENS" T end; fail]|].
    split; [symex_reg HR (19%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia]|].
    split; [symex_reg HR (13%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (14%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (15%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
  Qed.

  (** LENS refused (ret at +0xcc4): the message, a2 = put, mode = BAD, the head (s3 = left, kept by the call) *)
  Lemma tab_lens_bad : forall ret, 0 <= ret < 2 ^ 64 -> ret <> 0 -> getr R 10 = zw ret -> getr R 19 = zw left ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw tab_LR) M s6a_rom)
      (mkst R' (zw pcb_disp)
         (wbytes (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 tab_msg_lens)) (zw (S + 8)) (Z_to_le_bytes 4 BAD))
                 (zw (FA + 392)) (Z_to_le_bytes 8 left)) s6a_rom)
      /\ getr R' 19 = zw left /\ getr R' 12 = zw PT
      /\ (forall q, reg_in q [10; 11; 12]%bv = false -> getr R' q = getr R q).
  Proof using fx M R FA S ZP FN left PT H9 HFA HS HSa HZ HZa Hlf DS DZS DZF AmS AmZ AmF HFN C184 ShZ C192 C368 Sh8 C376 Cbad C296 WZ W8 W392 RNG FpF FpS FpSs FpZ FpZs.
    intros ret Hr Hr0 H10 H19. pre. unfold tab_LR, tab_msg_lens.
    symexF_open s6a_segs itD_C 40%nat [false; true; false; true]
      [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (ELit 0);
       RVal (EVar 38%nat); RVal (ELit 16209)]
      [(9, EVar 32%nat); (10, EVar 33%nat); (19, EVar 39%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^60); (35%nat, 2^64); (36%nat, 2^48); (37%nat, 2^60); (38%nat, 2^48);
       (39%nat, 2^63)]
      NoRegions [FA; ret; shadow_of (ZP + 48); PT mod 2 ^ 64; ZP + 48; shadow_of (S + 8); S + 8; left] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0xcc4))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LBAD" G end.
    dshow. exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-LBAD" T end; fail]|].
    split; [symex_reg HR (19%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; first [reflexivity | apply zw_mod]| fr_done Hfr].
  Qed.

  (** DISTS refused (ret at +0x1418): the same with "invalid distances set" *)
  Lemma tab_dists_bad : forall ret, 0 <= ret < 2 ^ 64 -> ret <> 0 -> getr R 10 = zw ret -> getr R 19 = zw left ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw tab_DR) M s6a_rom)
      (mkst R' (zw pcb_disp)
         (wbytes (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 tab_msg_dists)) (zw (S + 8)) (Z_to_le_bytes 4 BAD))
                 (zw (FA + 392)) (Z_to_le_bytes 8 left)) s6a_rom)
      /\ getr R' 19 = zw left /\ getr R' 12 = zw PT
      /\ (forall q, reg_in q [10; 11; 12]%bv = false -> getr R' q = getr R q).
  Proof using fx M R FA S ZP FN left PT H9 HFA HS HSa HZ HZa Hlf DS DZS DZF AmS AmZ AmF HFN C184 ShZ C192 C368 Sh8 C376 Cbad C296 WZ W8 W392 RNG FpF FpS FpSs FpZ FpZs.
    intros ret Hr Hr0 H10 H19. pre. unfold tab_DR, tab_msg_dists.
    symexF_open s6a_segs itD_C 40%nat [false; true; true; true]
      [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (ELit 0);
       RVal (EVar 38%nat); RVal (ELit 16209)]
      [(9, EVar 32%nat); (10, EVar 33%nat); (19, EVar 39%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^60); (35%nat, 2^64); (36%nat, 2^48); (37%nat, 2^60); (38%nat, 2^48);
       (39%nat, 2^63)]
      NoRegions [FA; ret; shadow_of (ZP + 48); PT mod 2 ^ 64; ZP + 48; shadow_of (S + 8); S + 8; left] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1418))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DBAD" G end.
    dshow. exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-DBAD" T end; fail]|].
    split; [symex_reg HR (19%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; first [reflexivity | apply zw_mod]| fr_done Hfr].
  Qed.

  (** LENS accepted: distcode = next (frame 168), distbits = 6 (frame 120), inflate_table(DISTS, lens + nlen, ndist, ..) *)
  Lemma tab_lens_ok : forall nx nl nd, 0 <= nx < 2 ^ 48 -> 257 <= nl <= 286 -> 1 <= nd <= 30 ->
    getr R 10 = zw 0 -> getr R 20 = zw ((S + 148) / 2 ^ 3 + 2147450880) ->
    cell s6a_segs M (FA + 0) 8 ((S + 160) / 2 ^ 3 + 2147450880) -> cell s6a_segs M (FA + 168) 8 (S + 128) ->
    cell s6a_segs M (FA + 128) 8 (S + 160) -> cell s6a_segs M (S + 160) 8 nx -> cell s6a_segs M (FA + 120) 8 (S + 140) ->
    cell s6a_segs M (FA + 88) 8 ((S + 152) / 2 ^ 3 + 2147450880) -> cell s6a_segs M (FA + 232) 8 (S + 148) ->
    cell s6a_segs M (FA + 224) 8 (S + 152) ->
    cell s6a_segs M (S + 148) 4 nl -> cell s6a_segs M (S + 152) 4 nd ->
    cell s6a_segs M (FA + 440) 8 (S + 168) -> cell s6a_segs M (FA + 56) 8 (S + 808) ->
    (forall x : word, S + 128 <= bv_unsigned x < S + 144 -> M x <> None) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw tab_LR) M s6a_rom)
      (mkst R' (zw AddrA.f_inflate_table)
         (wbytes (wbytes M (zw (S + 128)) (Z_to_le_bytes 8 nx)) (zw (S + 140)) (Z_to_le_bytes 4 6)) s6a_rom)
      /\ getr R' 10 = zw 2 /\ getr R' 11 = zw (S + 168 + nl * 2 ^ 1) /\ getr R' 12 = zw nd
      /\ getr R' 13 = zw (S + 160) /\ getr R' 14 = zw (S + 140) /\ getr R' 15 = zw (S + 808) /\ getr R' 1 = zw tab_DR
      /\ (forall q, reg_in q [1; 10; 11; 12; 13; 14; 15]%bv = false -> getr R' q = getr R q).
  Proof using fx M R FA S ZP FN left PT H9 H25 HFA HS HSa HZ Hlf DS DZS DZF AmS AmZ AmF HFN Zs C296 RNG FpF FpS FpSs.
    intros nx nl nd Hnx Hnl Hnd H10 H20 C8 C168 C120 Cnx C112 C88 C232 C216 Cnl Cnd C440 C48 WS. pre.
    rewrite (Z.add_0_r FA) in C8.
    unfold tab_LR, tab_DR.
    pose proof (shadow_of_range (S + 160) ltac:(lia)) as R144. pose proof (shadow_of_range (S + 128) ltac:(lia)) as R112.
    pose proof (shadow_of_range (S + 140) ltac:(lia)) as R124. pose proof (shadow_of_range (S + 148) ltac:(lia)) as R132.
    pose proof (shadow_of_range (S + 152) ltac:(lia)) as R136.
    rewrite shadow_of_div in R144, R112, R124, R132, R136. unfold SHB in R144, R112, R124, R132, R136.
    symexF_open s6a_segs itTab_C 60%nat [true; true; true; true; true; true]
      [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat);
       RVal (EVar 38%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat);
       RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (EVar 45%nat)]
      [(9, EVar 32%nat); (10, ELit 0); (20, EVar 33%nat); (25, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 2^60); (35%nat, 2^48); (36%nat, 2^48); (37%nat, 2^48); (38%nat, 2^48);
       (39%nat, 2^60); (40%nat, 2^48); (41%nat, 287); (42%nat, 2^48); (43%nat, 31); (44%nat, 2^48); (45%nat, 2^48)]
      NoRegions [FA; (S + 148) / 2 ^ 3 + 2147450880; (S + 160) / 2 ^ 3 + 2147450880; S + 128; S + 160; nx; S + 140;
                 (S + 152) / 2 ^ 3 + 2147450880; S + 148; nl; S + 152; nd; S + 168; S + 808]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0xcc4))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LOK" G end.
    dshow. exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-LOK" T end; fail]|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; first [reflexivity | f_equal; lia
                                                             | match goal with |- ?G => idtac "G11-LOK" G end; fail]|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia]|].
    split; [symex_reg HR (13%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (14%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (15%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
  Qed.

  (** DISTS accepted: mode = LEN (BAD - 9), a2 = put, s4 = (S + 108) >> 3 from frame 240, into LEN's arm +0x14d4 *)
  Lemma tab_dists_ok : forall SV, 0 <= SV < 2 ^ 64 -> getr R 10 = zw 0 -> cell s6a_segs M (FA + 240) 8 SV ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw tab_DR) M s6a_rom)
                  (mkst R' (zw (pcb_arm LEN)) (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 LEN)) s6a_rom)
      /\ getr R' 20 = zw SV /\ getr R' 12 = zw PT
      /\ (forall q, reg_in q [10; 11; 12; 20]%bv = false -> getr R' q = getr R q).
  Proof using fx M R FA S ZP FN left PT H9 HFA HS HSa HZ Hlf DS DZS DZF AmS AmZ AmF HFN C368 Sh8 C376 Cbad C296 W8 RNG FpF FpS FpSs.
    intros SV HSV H10 C240. pre. unfold tab_DR, pcb_arm, LEN. cbn [Z.eqb Pos.eqb TABLE STORED TYPE LEN]. symex_pc_lit.
    symexF_open s6a_segs itLen_C 20%nat [true; true]
      [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (ELit 16209); RVal (EVar 35%nat); RVal (EVar 36%nat)]
      [(9, EVar 32%nat); (10, ELit 0)]
      [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 2^64); (35%nat, 2^48); (36%nat, 2^64)]
      NoRegions [FA; shadow_of (S + 8); PT mod 2 ^ 64; S + 8; SV] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1418))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw. 1: tw.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DOK" G end.
    dshow. exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-DOK" T end; fail]|].
    split; [symex_reg HR (20%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; first [reflexivity | apply zw_mod]| fr_done Hfr].
  Qed.
End T.
End FXG.
