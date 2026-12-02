(*            (shared C5               , rules               ):                                 ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* ZIB_A, arm group LEN (g-residue,           ): LEN's slow path on the dsl ASan image, a link at here (the ASan twin
   of J6BP/IbA_LenSym2p's ls_link_hit / ls_link_miss), in the footprint form: from here (ls_B, +0x17bc) here.val /
   here.op read behind their shadow checks; 1 <= op <= 15: &lencode (frame 424) behind its shadow check (s3 since
   IbA_LenSym1a), s4 = the mask of here.bits + here.op, lencode, the second-level entry at
   ((hold & mask) >> here.bits) + here.val (IbA_LenSym2p.ls_idx2) and its bits byte (shadow-checked); s9 = here.val.
   here.bits + here2.bits <= bits goes to the second level's hit ls_B2 (+0x1914), else s11 = bits and its loop head
   ls_H2 (+0x1854). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6BP Require Import IbA_LenSp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require Import IbA_LenSym2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_LenFast2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_LenSym1a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*             (    , proof only): keep only the Z-arithmetic facts before a whole-context Z.div_mod_to_equations
   (w55 Ltac profile: 72 percent of InitBlk6a's run-320 sentence was that tactic generalizing every division in the
   context). The 11-15 tactics stay as the fallback of each first [..]. *)
Local Ltac is_arithZ T :=
  lazymatch T with
  | ?A /\ ?B => is_arithZ A; is_arithZ B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arith :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithZ T then fail else clear H
         end.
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
(* the second-level index as the machine computes it (IbA_LenSym2p's ls2_side) *)
Local Ltac sums_small :=
  repeat match goal with |- context [(?a + ?b) mod 2 ^ 64] => rewrite (Z.mod_small (a + b) (2 ^ 64)) by lia end.
Local Ltac idx2 := sums_small; rewrite ?ls_idx2_probe by lia; unfold ls_idx2 in *; rewrite ?Z.mod_small by lia.
Local Ltac ls_side TAB :=
  idx2;
  lazymatch goal with
  | |- exists bs, rdn _ _ (zw _) 1 = Some bs /\ bytes_le_to_Z bs = code_bits _ =>
      apply (ctab_read_bits s6a_segs _ _ _ _ _ _ TAB); lia
  | |- exists bs, rdn _ _ (zw _) 1 = Some bs /\ bytes_le_to_Z bs = code_op _ =>
      apply (ctab_read_op s6a_segs _ _ _ _ _ _ TAB); lia
  | |- exists bs, rdn _ _ (zw _) 2 = Some bs /\ bytes_le_to_Z bs = code_val _ =>
      apply (ctab_read_val s6a_segs _ _ _ _ _ _ TAB); lia
  end.
Local Ltac regv HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q;
  first [reflexivity | rewrite ls_mask_reg by lia; reflexivity | idx2; f_equal; rewrite ?szwrap32_small, ?szwrap64_small by lia; lia].
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.


(* zlib 1.4 (unit-d           , read off                                 ; paths FFFTFT / FFFTFF by
                       ): from here ls_B (+ 0x1774; a0 = the entry, s8 = here.bits) the shadow bytes of entry + 2 and
   entry, s10 = here.val, a0 = here.op; 1 <= op <= 15: &lencode's shadow (s3), + 0x17b8: s6 = the mask of here.bits +
   here.op, lencode (frame 424), the second-level entry (IbA_LenSym2p.ls_idx2) and its bits byte (shadow-checked, into
   a2); here.bits + here2.bits <= bits goes to the second level's hit ls_B2 = + 0x18d0, else `mv s4,s2` and its loop
   head ls_H2 = + 0x180c *)
Definition ls_B2 : Z := (addr! (AddrA.f_inflateBack + 0x18d0)).   (* the second level's hit; 1.3.1: + 0x1914 *)
Definition ls_H2 : Z := (addr! (AddrA.f_inflateBack + 0x180c)).   (* its loop head; 1.3.1: + 0x1854 *)
Definition lsL_C : cfg := CFG [] [] [] [ls_B2; ls_H2] [].

Section Link.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S A n i hold bits : Z) (tab : Z -> Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H10 : getr R 10 = zw (A + 4 * i).
  Hypothesis H22 : getr R 24 = zw (code_bits (tab i)).
  Hypothesis H26 : getr R 27 = zw hold.
  Hypothesis H18 : getr R 18 = zw bits.
  Hypothesis H24 : getr R 25 = zw SHB.
  Hypothesis H19 : getr R 19 = zw ((S + 120) / 2 ^ 3 + 2147450880).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HA : 0 < A.
  Hypothesis HAn : A + 4 * n <= 2 ^ 47.
  Hypothesis Hi : 0 <= i < n.
  Hypothesis Hop : 1 <= code_op (tab i) <= 15.
  Hypothesis Hbo : code_bits (tab i) + code_op (tab i) <= 15.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hb : code_bits (tab i) <= bits < 64.
  Hypothesis Hix : ls_idx2 (tab i) hold < n.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmA : LayoutA.amem_rng A (4 * n).
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis ZA : shz0 s6a_segs M A (4 * n).
  Hypothesis TAB : cells s6a_segs M A 4 4 n tab.
  Hypothesis C424 : cell s6a_segs M (FA + 424) 8 (S + 120).
  Hypothesis C104 : cell s6a_segs M (S + 120) 8 A.
  Hypothesis Rf : rng RNG FA 472.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis RA : rng RNG A (4 * n).
  Hypothesis RAsh : rng RNG (A / 2 ^ 3 + 2147450880) ((A + 4 * n - 1) / 2 ^ 3 - A / 2 ^ 3 + 1).

  (** the link's second-level entry: to ls_B2 when it needs no byte, else s4 = bits and ls_H2. zlib 1.4: s6 = the
      mask, s10 = here.val, a2 = here2.bits (1.3.1: s4 / s9 / s11) *)
  Lemma ls_link : forall hit : bool,
    (if hit then code_bits (tab i) + code_bits (tab (ls_idx2 (tab i) hold)) <= bits
     else bits < code_bits (tab i) + code_bits (tab (ls_idx2 (tab i) hold))) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ls_B) M s6a_rom) (mkst R' (zw (if hit then ls_B2 else ls_H2)) M s6a_rom)
      /\ getr R' 10 = zw (A + 4 * ls_idx2 (tab i) hold) /\ getr R' 12 = zw (code_bits (tab (ls_idx2 (tab i) hold)))
      /\ getr R' 22 = zw (Z.ones (code_bits (tab i) + code_op (tab i))) /\ getr R' 26 = zw (code_val (tab i))
      /\ (hit = false -> getr R' 20 = zw bits)
      /\ (forall q, reg_in q [10; 11; 12; 20; 22; 26]%bv = false -> getr R' q = getr R q).
  Proof using H9 H10 H22 H26 H18 H24 H19 HFA HS HA HAn Hi Hop Hbo Hh Hb Hix AmS AmA ZS ZA TAB C424 C104
              Rf Rs Rsh RA RAsh.
    intros hit Ht.
    pose proof (code_bits_range (tab i)). pose proof (code_val_range (tab i)). pose proof (code_op_range (tab i)).
    pose proof (ls_idx2_nonneg (tab i) hold) as I0.
    pose proof (code_bits_range (tab (ls_idx2 (tab i) hold))) as Rb2.
    unfold SHB in H24. unfold ls_B, ls_B2, ls_H2. symex_pc_lit.
    destruct hit.
    - symexF_open s6a_segs lsL_C 50%nat [false; false; false; true; false; true]
        [RVal (ELit 0); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat);
         RVal (EVar 41%nat); RVal (ELit 0); RVal (EVar 42%nat)]
        [(9, EVar 32%nat); (10, EVar 33%nat); (24, EVar 34%nat); (27, EVar 35%nat); (18, EVar 36%nat);
         (25, ELit 2147450880); (19, EVar 37%nat)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 16); (35%nat, 2^64); (36%nat, 64); (37%nat, 2^60);
         (38%nat, 65536); (39%nat, 16); (40%nat, 2^60); (41%nat, 2^48); (42%nat, 256)]
        NoRegions [FA; A + 4 * i; code_bits (tab i); hold; bits; (S + 120) / 2 ^ 3 + 2147450880; code_val (tab i);
                   code_op (tab i); S + 120; A; code_bits (tab (ls_idx2 (tab i) hold))]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1774))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try idx2.
      all: try sh_rd.
      all: try sh_sep.
      all: try sh_sep1.
      all: try side.
      all: try (ls_side TAB).
      all: try (idx2; symexF_acc).
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => first [ (keep_arith; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ] end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LLH" G end.
      exists R'. split; [hms Hms|].
      split; [regv HR (10%bv : reg)|]. split; [regv HR (12%bv : reg)|]. split; [regv HR (22%bv : reg)|].
      split; [regv HR (26%bv : reg)|]. split; [intros E; discriminate E|]. fr_done Hfr.
    - symexF_open s6a_segs lsL_C 50%nat [false; false; false; true; false; false]
        [RVal (ELit 0); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat);
         RVal (EVar 41%nat); RVal (ELit 0); RVal (EVar 42%nat)]
        [(9, EVar 32%nat); (10, EVar 33%nat); (24, EVar 34%nat); (27, EVar 35%nat); (18, EVar 36%nat);
         (25, ELit 2147450880); (19, EVar 37%nat)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 16); (35%nat, 2^64); (36%nat, 64); (37%nat, 2^60);
         (38%nat, 65536); (39%nat, 16); (40%nat, 2^60); (41%nat, 2^48); (42%nat, 256)]
        NoRegions [FA; A + 4 * i; code_bits (tab i); hold; bits; (S + 120) / 2 ^ 3 + 2147450880; code_val (tab i);
                   code_op (tab i); S + 120; A; code_bits (tab (ls_idx2 (tab i) hold))]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1774))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try idx2.
      all: try sh_rd.
      all: try sh_sep.
      all: try sh_sep1.
      all: try side.
      all: try (ls_side TAB).
      all: try (idx2; symexF_acc).
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => first [ (keep_arith; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ] end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LLM" G end.
      exists R'. split; [hms Hms|].
      split; [regv HR (10%bv : reg)|]. split; [regv HR (12%bv : reg)|]. split; [regv HR (22%bv : reg)|].
      split; [regv HR (26%bv : reg)|]. split; [intros _; regv HR (20%bv : reg)|]. fr_done Hfr.
  Qed.
End Link.
End FXG.
